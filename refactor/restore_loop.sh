#!/bin/bash
# Usage: refactor/restore_loop.sh   (after an experimental bulk deletion; see refactor/remove_dead.py)
# Build; restore every changed file that fails (or, if it has no changes, the changed files it imports); repeat.
cd "$(dirname "$0")/.."
for i in $(seq 1 30); do
  out=$(LEAN_NUM_THREADS=24 lake build 2>&1)
  if echo "$out" | grep -q "Build completed successfully"; then echo "wave $i: green"; exit 0; fi
  mods=$(echo "$out" | grep -oP '^✖ \[\d+/\d+\] Building \K\S+')
  echo "wave $i: failing $(echo $mods | wc -w): $mods"
  # names reported unknown: restore the file that defined them
  for n in $(echo "$out" | grep -oP "Unknown (identifier|constant) \`\K[^\`]+" | sort -u); do
    short=${n##*.}
    for g in $(git grep -lP "(theorem|lemma|def|instance|abbrev) $short\b" HEAD -- '*.lean' | sed 's/^HEAD://'); do
      if ! git diff --quiet -- "$g"; then git checkout -q -- "$g"; echo "  restored $g (defines $short)"; fi
    done
  done
  for m in $mods; do
    f=${m//./\/}.lean
    if ! git diff --quiet -- "$f"; then git checkout -q -- "$f"; echo "  restored $f"
    else
      for imp in $(grep -oP '^import \K\S+' "$f"); do
        g=${imp//./\/}.lean
        if [ -f "$g" ] && ! git diff --quiet -- "$g"; then git checkout -q -- "$g"; echo "  restored import $g (for $f)"; fi
      done
    fi
  done
done
echo "gave up after 30 waves"
