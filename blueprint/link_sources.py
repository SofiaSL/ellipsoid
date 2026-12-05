#!/usr/bin/env python3
"""Point the blueprint's Lean declaration links at the GitHub sources.

leanblueprint links every declaration to `<dochome>/find/#doc/<name>`, which needs a hosted
doc-gen4 site. This repository has none, so after `leanblueprint web` this script rewrites those
links in blueprint/web/*.html to `<github>/blob/<branch>/<file>#L<start>-L<end>`, using
blueprint/decl_locations.json (regenerate it with `lake env lean blueprint/decl_locations.lean`
whenever the Lean sources change).

Usage, from the repository root:  python3 blueprint/link_sources.py [--branch main]
"""
import argparse
import html
import json
import pathlib
import re
import sys

here = pathlib.Path(__file__).resolve().parent
web_tex = (here / "src" / "web.tex").read_text()
github = re.search(r"\\github\{([^}]*)\}", web_tex).group(1).rstrip("/")
dochome = re.search(r"\\dochome\{([^}]*)\}", web_tex).group(1).rstrip("/")

parser = argparse.ArgumentParser()
parser.add_argument("--branch", default="main")
branch = parser.parse_args().branch

locations = json.loads((here / "decl_locations.json").read_text())
pattern = re.compile(re.escape(dochome) + r"/find/#doc/([^\"'<>\s]+)")
missing = set()


def replace(match):
    name = html.unescape(match.group(1))
    if name not in locations:
        missing.add(name)
        return match.group(0)
    path, start, end = locations[name]
    return f"{github}/blob/{branch}/{path}#L{start}-L{end}"


count = 0
for page in sorted((here / "web").glob("*.html")):
    text = page.read_text()
    new, n = pattern.subn(replace, text)
    if n:
        page.write_text(new)
        count += n
print(f"rewrote {count - len(missing)} links to {github} ({branch})")
if missing:
    print("no location for:", ", ".join(sorted(missing)), file=sys.stderr)
    sys.exit(1)
