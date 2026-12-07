#!/usr/bin/env python3
"""Replace duplicate theorems by a canonical copy.

Input: a JSON plan, a list of {"canon": [name, module], "dups": [[name, module], ...]}.
Names are the de-privatized full names from `decls.jsonl`.

For every duplicate this
  * deletes its declaration (the source range from `decls.jsonl`, docstring included),
  * rewrites every reference to it in the files of its users (found from `decls.jsonl`) to the
    canonical theorem's full name, and drops it from `open private ... from` lines,
  * makes the canonical theorem public if it was private.

The canonical module must be upstream of every duplicate's module, so callers need no new imports.
Usage: python3 refactor/dedup.py PLAN.json [--dry-run]
"""
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
IDENT = re.compile(r"[\w'.!?]+", re.UNICODE)


def file_of(module):
    return ROOT / (module.replace(".", "/") + ".lean")


def suffixes(full):
    parts = full.split(".")
    return {".".join(parts[i:]) for i in range(len(parts))}


_IMPORTS = {}


def upstream(module, _seen=None):
    """Modules imported by `module`, transitively (project modules only)."""
    if not _IMPORTS:
        for p in ROOT.rglob("*.lean"):
            if ".lake" in p.parts or p.parts[len(ROOT.parts)] == "refactor":
                continue
            m = p.with_suffix("").relative_to(ROOT).as_posix().replace("/", ".")
            _IMPORTS[m] = [l.split()[1] for l in p.read_text().splitlines()
                           if l.startswith("import ")]
    seen = set() if _seen is None else _seen
    for i in _IMPORTS.get(module, []):
        if i in _IMPORTS and i not in seen:
            seen.add(i)
            upstream(i, seen)
    return seen


def main():
    plan = json.load(open(sys.argv[1]))
    dry = "--dry-run" in sys.argv
    decls = {}
    users = defaultdict(set)
    for line in (ROOT / "refactor" / "decls.jsonl").open():
        d = json.loads(line)
        decls[(d["name"], d["module"])] = d
        for c in set(d["body_consts"]) | set(d["type_consts"]):
            users[c].add(d["module"])

    deletions = defaultdict(list)          # file -> [(start, stop, short)]
    renames = defaultdict(list)            # file -> [(dup_full, canon_full)]
    publicize = []                         # (file, start, stop)
    imports = defaultdict(set)             # file -> modules to import
    for g in plan:
        cname, cmod = g["canon"]
        # a canonical copy written by hand is not in decls.jsonl yet: treat it as public
        cd = decls.get(tuple(g["canon"]), {"private": False, "body_consts": [], "start": 0})
        if cd["private"]:
            publicize.append((file_of(cmod), cd["start"], cd["stop"]))
            # once public, `open private canon from M` is an error: drop it there (the rename
            # pass below rewrites uses to the full name)
            short = cname.split(".")[-1]
            pat = re.compile(rf"^open private .*\b{re.escape(short)}\b.* from {re.escape(cmod)}\s*$",
                             re.M)
            for p in ROOT.rglob("*.lean"):
                if ".lake" not in p.parts and pat.search(p.read_text()):
                    renames[p].append((cname, cname))
        for dname, dmod in g["dups"]:
            d = decls[(dname, dmod)]
            # Refuse plans that would delete the proof the canonical copy is a wrapper around,
            # or keep a copy that is declared after users of the deleted one in the same file.
            if any(c == dname or c.endswith("." + dname) for c in cd["body_consts"]):
                sys.exit(f"{cname} is a wrapper around {dname}; keep {dname} instead")
            if dmod == cmod and d["start"] < cd["start"]:
                sys.exit(f"{dname} precedes {cname} in {dmod}; keep the earlier one")
            deletions[file_of(dmod)].append((d["start"], d["stop"], dname.split(".")[-1]))
            if dmod != cmod and cmod not in upstream(dmod):
                imports[file_of(dmod)].add(cmod)
            # private names are recorded mangled in body_consts; match on the user-facing name too
            mods = users.get(dname, set()) | {dmod}
            for k, v in users.items():
                if k.endswith("." + dname) and k.startswith("_private"):
                    mods |= v
            for m in mods:
                renames[file_of(m)].append((dname, cname))
            if d["private"]:
                # users through `open private x from M` are recorded under mangled names; scan text
                short = dname.split(".")[-1]
                pat = re.compile(rf"^open private .*\b{re.escape(short)}\b.* from {re.escape(dmod)}\s*$",
                                 re.M)
                for p in ROOT.rglob("*.lean"):
                    if ".lake" not in p.parts and pat.search(p.read_text()):
                        renames[p].append((dname, cname))

    for f, ms in imports.items():
        for m in ms:
            if f.with_suffix("").relative_to(ROOT).as_posix().replace("/", ".") in upstream(m) | {m}:
                sys.exit(f"importing {m} into {f.relative_to(ROOT)} would create a cycle")
    files = set(deletions) | set(renames) | {f for f, _, _ in publicize} | set(imports)
    for f in sorted(files):
        lines = f.read_text().splitlines(keepends=True)
        for _, start, stop in [p for p in publicize if p[0] == f]:
            for i in range(start - 1, stop):
                if re.search(r"\bprivate\s+(theorem|lemma|instance)\b", lines[i]):
                    lines[i] = re.sub(r"\bprivate\s+", "", lines[i], count=1)
                    break
        for start, stop, short in sorted(deletions.get(f, []), reverse=True):
            block = "".join(lines[start - 1:stop])
            if not re.search(rf"\b(theorem|lemma|instance)\s+\S*{re.escape(short)}\b", block):
                sys.exit(f"range check failed: {f}:{start}-{stop} does not declare {short}")
            # `include x in` / `omit [C] in` prefixes sit outside the declaration range
            while start >= 2 and re.match(r"(include|omit|open|set_option|variable)\b.*\bin\s*$",
                                          lines[start - 2]):
                start -= 1
            if "@[" in block.split("theorem")[0]:
                print(f"note: deleting attributed {short} in {f.relative_to(ROOT)}: "
                      f"{block.split('theorem')[0].strip()[:80]}")
            del lines[start - 1:stop]
            # collapse a now-doubled blank line
            if start - 2 >= 0 and start - 1 < len(lines) and not lines[start - 2].strip() \
                    and not lines[start - 1].strip():
                del lines[start - 1]
        text = "".join(lines)
        if f in imports:
            last = max(m.end() for m in re.finditer(r"^import \S+\n", text, re.M))
            text = text[:last] + "".join(f"import {m}\n" for m in sorted(imports[f])) + text[last:]
        for dup, canon in renames.get(f, []):
            sfx = suffixes(dup)

            def opl(m):
                names = [n for n in m.group(1).split() if n not in sfx]
                return f"open private {' '.join(names)} from {m.group(2)}\n" if names else ""
            text = re.sub(r"^open private ((?:[\w'.]+\s+)+?)from (\S+)\n", opl, text, flags=re.M)
            text = IDENT.sub(lambda m: canon if m.group(0) in sfx else m.group(0), text)
        if dry:
            print(f"would edit {f.relative_to(ROOT)}")
        else:
            f.write_text(text)
    print(f"{sum(len(v) for v in deletions.values())} deletions in {len(deletions)} files; "
          f"{len(files)} files touched")


if __name__ == "__main__":
    main()
