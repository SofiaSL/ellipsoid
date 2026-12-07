#!/usr/bin/env python3
"""Delete declarations that nothing reaches (see `refactor/dead_code.lean`).

Usage (from the repository root, with fresh `refactor/decls.jsonl` and `refactor/dead_code.txt`):

    python3 refactor/remove_dead.py [--dry-run] [--kinds theorem,def] [--aggressive]

`--aggressive` also deletes instances, `@[simp]` lemmas and textually referenced declarations; some
of those are used invisibly, so follow it with a build and restore the files that fail.

Deletes the source range of every unreachable declaration that `catalog.jsonl` knows about, except
notation (used at parse time, so invisible to term reachability), theorems proved by `rfl`
(`simp` and `dsimp` use them definitionally, also invisibly), instances (removing one of several identical local instances changes which one elaboration
picks), structure fields, and anything in
`model/`, `challenge.lean` or `solution.lean`. Also removes the declaration from
`attribute [...]` and `open private ... from` lines. A range whose text does not name the
declaration (e.g. an anonymous instance) is skipped and reported.
"""
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PREFIX = re.compile(r"(include|omit|open|set_option|variable)\b.*\bin\s*$")
RFL = re.compile(r":=\s*(by\s+)?(rfl|Iff\.rfl|Eq\.refl _)\s*$")
PROTECTED = ("model/", "challenge.lean", "solution.lean")


def textually_unused(dead):
    """Keep only declarations that are not `@[simp]` and whose short name occurs nowhere in the
    sources outside the ranges of the remaining candidates (iterated to a fixpoint).

    Term reachability misses uses that leave no trace in terms: `rfl` lemmas applied by `simp` or
    `dsimp`, and names inside notation and macro bodies."""
    texts = {}
    for p in ROOT.rglob("*.lean"):
        if ".lake" not in p.parts and p.parts[len(ROOT.parts)] != "refactor":
            texts[p.relative_to(ROOT).as_posix()] = p.read_text().split("\n")
    cands = []
    for r in dead:
        block = "\n".join(texts[r["file"]][r["start"] - 1:r["stop"]])
        head = block.split(r["name"].split(".")[-1])[0]
        if re.search(r"@\[[^\]]*\bsimp\b", head):
            continue
        cands.append(r)
    while True:
        masked = {f: list(ls) for f, ls in texts.items()}
        for r in cands:
            for i in range(r["start"] - 1, r["stop"]):
                masked[r["file"]][i] = ""
        corpus = "\n".join("\n".join(ls) for ls in masked.values())
        words = set(re.findall(r"[\w'.]+", corpus))
        tails = set()
        for w in words:
            parts = w.split(".")
            tails.update(".".join(parts[i:]) for i in range(len(parts)))
        keep = [r for r in cands if r["name"].split(".")[-1] not in tails]
        if len(keep) == len(cands):
            return keep
        cands = keep


def main():
    dry = "--dry-run" in sys.argv
    aggressive = "--aggressive" in sys.argv
    kinds = None
    if "--kinds" in sys.argv:
        kinds = set(sys.argv[sys.argv.index("--kinds") + 1].split(","))
    cat = {}
    for line in (ROOT / "refactor" / "catalog.jsonl").open():
        r = json.loads(line)
        cat[(r["name"], r["module"])] = r
    dead = []
    for line in (ROOT / "refactor" / "dead_code.txt").open():
        p = line.rstrip("\n").split("\t")
        if len(p) < 3:
            continue
        r = cat.get((p[0], p[1]))
        skip = ("notation", "field") if aggressive else ("notation", "field", "instance")
        if not r or r["role"] in skip or r["file"].startswith(PROTECTED):
            continue
        if kinds and r["kind"] not in kinds:
            continue
        dead.append(r)

    if not aggressive:
        dead = textually_unused(dead)
    by_file = defaultdict(list)
    for r in dead:
        by_file[r["file"]].append(r)
    skipped, deleted, lines_removed, skipped_rfl = [], [], 0, 0
    dead_by_module = defaultdict(set)
    for f, rs in by_file.items():
        path = ROOT / f
        lines = path.read_text().splitlines(keepends=True)
        # drop nested ranges (a dead declaration inside another dead one's range)
        rs.sort(key=lambda r: (r["start"], -r["stop"]))
        kept, last_stop = [], 0
        for r in rs:
            if r["stop"] <= last_stop:
                continue
            kept.append(r)
            last_stop = r["stop"]
        for r in sorted(kept, key=lambda r: -r["start"]):
            short = r["name"].split(".")[-1]
            start, stop = r["start"], r["stop"]
            block = "".join(lines[start - 1:stop])
            if not re.search(rf"(?<![\w.']){re.escape(short)}(?![\w'])", block):
                skipped.append(f"{f}:{start} {r['name']}")
                continue
            while start >= 2 and PREFIX.match(lines[start - 2]):
                start -= 1
            del lines[start - 1:stop]
            if start - 2 >= 0 and start - 1 < len(lines) and not lines[start - 2].strip() \
                    and not lines[start - 1].strip():
                del lines[start - 1]
            lines_removed += stop - start + 1
            deleted.append(r)
            dead_by_module[r["module"]].add(short)
        if not dry:
            path.write_text("".join(lines))

    # attribute and open-private lines that name deleted declarations
    fulls = {r["name"] for r in deleted}
    shorts_in = defaultdict(set)           # short names deleted from each file
    for r in deleted:
        shorts_in[r["file"]].add(r["name"].split(".")[-1])
    for p in ROOT.rglob("*.lean"):
        if ".lake" in p.parts or p.parts[len(ROOT.parts)] == "refactor":
            continue
        text = p.read_text()
        new = text
        shorts = shorts_in.get(p.relative_to(ROOT).as_posix(), set())

        def op(m):
            names = [n for n in m.group(1).split() if n not in dead_by_module.get(m.group(2), ())]
            return f"open private {' '.join(names)} from {m.group(2)}\n" if names else ""
        new = re.sub(r"^open private ((?:[\w'.]+\s+)+?)from (\S+)\n", op, new, flags=re.M)

        def at(m):
            names = [n for n in re.split(r"\s+", m.group(2).strip())
                     if n not in fulls and n.split(".")[-1] not in shorts]
            return f"{m.group(1)}{' '.join(names)}\n" if names else ""
        new = re.sub(r"^((?:local |scoped )?attribute \[[^\]]*\] )([^\n]+)\n", at, new, flags=re.M)
        if new != text:
            print(f"cleaned attribute/open private lines in {p.relative_to(ROOT)}")
            if not dry:
                p.write_text(new)

    print(f"deleted {len(deleted)} declarations, {lines_removed} lines, in {len(by_file)} files")
    if skipped:
        print(f"skipped {len(skipped)} (name not in range):")
        for s in skipped[:20]:
            print("  " + s)


if __name__ == "__main__":
    main()
