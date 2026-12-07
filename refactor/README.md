# Refactor catalog

A machine-readable catalog of every declaration in the project, with a hierarchical classification
meant to guide refactoring.

## Regenerating

From the repository root, after a successful `lake build`:

```
lake env lean refactor/dump_decls.lean      # writes refactor/decls.jsonl (a few minutes)
python3 refactor/build_catalog.py           # writes catalog.jsonl, taxonomy.json, twins.json (seconds)
```

`dump_decls.lean` reads the elaborated environment (`import solution`), so names, kinds, source
ranges and the constants each statement and proof uses are exact. `refactor/` is not in the Lake
globs, so `lake build` never runs it. `challenge.lean` is not imported by `solution` and is not
cataloged.

## Files

| File | Content |
|---|---|
| `decls.jsonl` | Raw dump: one JSON object per declaration with name, module, kind, source range, conclusion head, binder count, and the constants used by the statement (`type_consts`) and the body (`body_consts`). |
| `catalog.jsonl` | One record per declaration (fields below). |
| `taxonomy.json` | The classification tree. Each node has `id`, `label`, `count`, `lines`, `proof_lines` and `children`. Leaves (L5) list `members` (catalog ids). Nodes at L4 and L5 also have `merge_potential_lines`. |
| `twins.json` | Every L5 group with two or more members (fields and notation excluded), ranked by `merge_potential_lines`. |

### `catalog.jsonl` fields

- `id`, `name`, `private`, `module`, `file`, `start`, `stop`: identity and location. The range includes the docstring and attributes.
- `lines`, `statement_lines`, `proof_lines`: line counts. `proof_lines` counts from the top-level `:=` (or `where`/`|`) to the end.
- `kind`: Lean kind (`theorem`, `def`, `inductive`).
- `role`, `domain`, `technique`: levels L1–L3 (see below).
- `family`, `twins`: levels L4–L5, given as full paths such as `eq/combinatorial/rewriting/F12/T0`.
- `nearest`: the most similar declaration within the same L3 node, with its `id`, `name` and cosine `similarity`.
- `head`, `binders`: head constant of the conclusion, and the number of leading binders.
- `tactics`: tactic name counts in the proof.
- `key_lemmas`: the project lemmas used most often in the body (theorems first).
- `statement`: the first 400 characters of the statement.
- `description`: one sentence. This is the first sentence of the docstring if there is one (4,984 declarations have one). Otherwise it is generated from the name, the classification, the size and the key lemmas.
- `part_of`: set on structure fields; it names the structure. Field lines are not counted in tree totals.

## Classification levels

Each level refines the previous one.

1. **L1 role:** what the declaration is.
   - Theorems: `eq` (identity), `le` (bound), `iff`, `exists`, `injective` (injectivity, surjectivity, bijectivity), `prop` (anything else).
   - Definitions: `construction` (equivalences, embeddings), `function` (other data), `predicate`, `type`, `instance`, `notation`, `field`.
2. **L2 domain:** where the statement lives, chosen by weighted counts of the library constants in the statement.
   - Domains: `probability`, `asymptotics`, `analysis`, `linear_algebra`, `polynomial`, `sums_cards`, `combinatorial`, `order_arith`.
   - `structural` means the statement uses only project constants.
3. **L3 technique:** the shape of the proof, from its tactic profile and size.
   - Values: `rfl`, `term` (term-mode wrapper or corollary), `automation` (one call), `rewriting`, `case_analysis`, `induction`, `calc_bound`, `construction`, `short_tactic` (8 lines or fewer), `mixed` (9–40 lines), `structured` (over 40 lines).
   - Every definition body is `data`.
4. **L4 family:** a data-driven cluster inside an L3 node.
   - Method: average-linkage clustering on cosine distance over TF-IDF features, with a distance cut of 0.55.
   - Features: constants used by the body and by the statement, tactic bigrams, identifiers in the proof, and a size bucket.
   - L3 nodes with more than 7,000 members would be split by top-level directory first; none currently are.
5. **L5 twins:** a tight cluster inside a family, with a distance cut of 0.2. These are near-duplicate proofs and the primary merge candidates.

## Caveats

- **L1–L3 are heuristic.** For example, a `def` whose type is `Sort` counts as a predicate when its statement mentions `Prop`. Spot checks look right, but individual records can be misclassified.
- **`merge_potential_lines` is an upper bound.** It is the proof lines of a group minus its largest member, which assumes every member can become a one-line corollary. The earlier lever 1 merges on this repository realized roughly half of such estimates. The loss comes from wrappers that downstream callers still need, and from differences that only look small as text.
- **Generated descriptions are not real descriptions.** When there is no docstring, the description is generated from the declaration's name, classification and lemmas, without reading the proof.
