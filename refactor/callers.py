#!/usr/bin/env python3
"""Find every declaration that uses a given constant.

Usage (from the repository root, after `lake env lean refactor/dump_decls.lean`):

    python3 refactor/callers.py NAME [NAME ...]      # callers of each name
    python3 refactor/callers.py --files NAME ...     # only the files, one per line
    python3 refactor/callers.py --unused PREFIX      # project decls under PREFIX with no users

NAME may be a full name or a unique suffix (e.g. `slot_ext`).
"""
import json
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DECLS = ROOT / "refactor" / "decls.jsonl"


def load():
    decls = [json.loads(l) for l in DECLS.open()]
    users = defaultdict(set)
    for d in decls:
        for c in set(d["body_consts"]) | set(d["type_consts"]):
            if c != d["name"]:
                users[c].add(d["name"])
    return {d["name"]: d for d in decls}, users


def file_of(d):
    return d["module"].replace(".", "/") + ".lean"


def resolve(name, by_name):
    if name in by_name:
        return [name]
    hits = [n for n in by_name if n == name or n.endswith("." + name)]
    return hits or [n for n in by_name if n.endswith(name)]


def main(argv):
    by_name, users = load()
    if argv[:1] == ["--unused"]:
        prefix = argv[1]
        for n, d in sorted(by_name.items()):
            if n.startswith(prefix) and not users.get(n):
                print(f"{n}\t{file_of(d)}:{d['start']}")
        return
    files_only = argv[:1] == ["--files"]
    for arg in argv[1:] if files_only else argv:
        for n in resolve(arg, by_name):
            us = sorted(users.get(n, ()))
            if files_only:
                for f in sorted({file_of(by_name[u]) for u in us if u in by_name}):
                    print(f)
                continue
            d = by_name[n]
            print(f"{n}  ({file_of(d)}:{d['start']})  {len(us)} users")
            for u in us:
                ud = by_name.get(u)
                loc = f"{file_of(ud)}:{ud['start']}" if ud else "?"
                print(f"  {u}\t{loc}")


if __name__ == "__main__":
    main(sys.argv[1:])
