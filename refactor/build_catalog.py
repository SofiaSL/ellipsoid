"""Build the refactor catalog from `refactor/decls.jsonl` (written by `dump_decls.lean`).

Outputs, all in `refactor/`:
  catalog.jsonl   one record per declaration (see README.md for the fields)
  taxonomy.json   the classification tree with counts, line totals and labels
  twins.json      L5 groups with at least two members, ranked by crude merge potential

Classification levels (cladistic: each level refines the previous one):
  L1 role       what the declaration is (equation, bound, iff, ..., construction, predicate)
  L2 domain     the mathematics its statement lives in (by the constants in the statement)
  L3 technique  the shape of the proof (rfl, term wrapper, automation, rewriting, cases, ...)
  L4 family     data-driven cluster inside an L3 node (average-linkage, cosine distance <= FAMILY_CUT)
  L5 twins      tight cluster inside a family (distance <= TWIN_CUT): near-duplicate proofs

Run with `python3 refactor/build_catalog.py` from the repository root.
"""
import collections
import json
import math
import re
import sys

import numpy as np
from scipy.cluster.hierarchy import fcluster, linkage
from scipy.sparse import csr_matrix

FAMILY_CUT = 0.55
TWIN_CUT = 0.2
MAX_BUCKET = 7000  # larger L3 nodes are split by top-level directory first

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped|partial|unsafe) )*"
    r"(theorem|lemma|def|abbrev|instance|structure|inductive|class)\b")

TACTICS = """rfl exact apply refine intro intros rintro obtain rcases cases induction fin_cases
interval_cases match split split_ifs by_cases by_contra contradiction exfalso absurd simp simp_all
simpa dsimp norm_num ring ring_nf field_simp linarith nlinarith positivity polyrith omega decide
gcongr calc rw rwa erw nth_rewrite conv congr ext funext constructor use exists left right subst
change show have let set suffices unfold delta aesop grind tauto trivial push_cast norm_cast
exact_mod_cast push_neg filter_upwards measurability continuity fun_prop bound exacts all_goals
any_goals repeat first try specialize generalize revert clear refine' convert apply_fun symm trans
infer_instance inferInstance native_decide termination_by decreasing_by""".split()
TACTIC_SET = set(TACTICS)

# ---------------------------------------------------------------- domain buckets (L2)
# Each statement constant is assigned to the first domain whose prefix matches; a domain's score is
# the weighted number of its constants. Instance plumbing (inst*, *.toX coercions) is ignored.
DOMAINS = [
    ("probability", "measure theory, integrals and probability", 3,
     ("MeasureTheory.", "ProbabilityTheory.", "ENNReal", "NNReal", "MeasurableSpace", "Measurable",
      "AEMeasurable", "AEStronglyMeasurable", "StronglyMeasurable", "Integrable")),
    ("asymptotics", "filters, limits and asymptotic bounds", 3,
     ("Filter.", "Asymptotics.", "nhds", "Topology.")),
    ("analysis", "real analysis and special functions", 3,
     ("Real.exp", "Real.log", "Real.sqrt", "Real.rpow", "Real.pi", "Real.cos", "Real.sin", "HasDerivAt",
      "deriv", "Differentiable", "Continuous", "intervalIntegral", "Complex.", "Real.cosh", "Real.sinh")),
    ("linear_algebra", "matrices, traces and linear maps", 2,
     ("Matrix", "EllipsoidFitting.Mat", "LinearMap", "Module.", "dotProduct", "LinearEquiv", "inner",
      "Inner.", "EuclideanSpace", "Orthonormal")),
    ("polynomial", "polynomials, monomials and finitely supported functions", 2,
     ("Polynomial", "MvPolynomial", "AddMonoidAlgebra", "Finsupp", "EllipsoidFitting.IsPolyFn")),
    ("sums_cards", "finite sums, products and cardinalities", 2,
     ("Finset.sum", "Finset.prod", "Finset.card", "Fintype.card", "Nat.card", "Multiset.", "Finset.powerset")),
    ("combinatorial", "finite combinatorial encodings (equivalences, Fin maps, sums, quotients, pairings)", 1,
     ("Equiv", "Function.Embedding", "Sum.", "Sum", "Sigma", "Quotient", "Setoid", "Fin.", "List",
      "SimpleGraph", "Sym2", "Finset", "Function.Injective", "Function.Surjective", "Option", "Subtype",
      "Relation.", "EllipsoidFitting.Graph.Wick", "Set.")),
    ("order_arith", "order and arithmetic in ℕ, ℤ, ℝ", 0.4,
     ("Nat.", "Int.", "HAdd", "HMul", "HSub", "HDiv", "HPow", "LE.le", "LT.lt", "abs", "Max", "Min",
      "Neg.neg", "Inv.inv", "Nat.cast")),
]
DOMAIN_DESC = {k: d for k, d, _, _ in DOMAINS}
DOMAIN_DESC["structural"] = "project-internal structure only (no significant library mathematics)"

ROLE_DESC = {
    "field": "structure field or constructor-generated projection (lines belong to the structure)",
    "notation": "local notation / syntax (generated parser declarations)",
    "instance": "type class instance",
    "eq": "equation / identity",
    "le": "inequality or bound",
    "iff": "characterization (iff)",
    "exists": "existence statement",
    "injective": "injectivity, surjectivity or bijectivity",
    "prop": "other property (membership, predicates, negations, conjunctions, ...)",
    "construction": "definition of data that builds an equivalence or embedding",
    "function": "definition of a function, number or other data",
    "predicate": "definition of a predicate (Prop-valued)",
    "type": "definition of a type (structure, inductive, abbrev of a type)",
}
TECH_DESC = {
    "rfl": "definitional (rfl / Iff.rfl / trivially by construction)",
    "term": "term-mode application of existing lemmas (corollary or wrapper)",
    "automation": "closed by one automation call (simp, omega, linarith, norm_num, ...)",
    "rewriting": "rewriting / simplification chain",
    "case_analysis": "case analysis (cases, rcases, fin_cases, split, by_cases, match)",
    "induction": "induction or recursion",
    "calc_bound": "calculation or bound chain (calc, gcongr, nlinarith, le_trans)",
    "construction": "explicit construction (structure fields, refine ⟨..⟩, Equiv.mk)",
    "structured": "long structured proof (> 40 lines) mixing several techniques",
    "mixed": "medium proof (9-40 lines) mixing several techniques",
    "short_tactic": "short tactic proof (a few steps)",
    "data": "definition body (data)",
}


def role_of(d):
    kind, head = d["kind"], d["head"]
    if kind == "inductive":
        return "type"
    if kind == "def":
        if head in ("Equiv", "Function.Embedding", "EquivLike", "Equiv.Perm"):
            return "construction"
        if head == "Sort":
            # either a type or a predicate; Prop-valued defs are recognized by their text below
            return "type_or_pred"
        return "function"
    if head == "Eq" or head == "HEq":
        return "eq"
    if head in ("LE.le", "LT.lt", "GE.ge", "GT.gt"):
        return "le"
    if head == "Iff":
        return "iff"
    if head in ("Exists", "ExistsUnique", "Nonempty", "Subtype"):
        return "exists"
    if head in ("Function.Injective", "Function.Surjective", "Function.Bijective",
                "Set.InjOn", "Function.LeftInverse", "Function.RightInverse"):
        return "injective"
    return "prop"


PLUMBING = re.compile(r"(^inst|\.inst|\.to[A-Z]|^Lean\.|OfNat|NatCast|^Real\.(instLE|instLT|lattice)|Decidable)")


def domain_of(consts):
    score = collections.Counter()
    for c in set(consts):
        if PLUMBING.search(c):
            continue
        for key, _, w, pats in DOMAINS:
            if any(c.startswith(p) for p in pats):
                score[key] += w
                break
    if not score:
        return "structural"
    best = max(score, key=score.get)
    return best if score[best] >= 1 else "structural"


def strip_comments(text):
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return re.sub(r"--[^\n]*", " ", text)


def split_statement(lines, header_idx):
    """Return (index of the line holding the top-level `:=`/`where`/`|`, column) or None."""
    depth = 0
    pairs = {"(": 1, "[": 1, "{": 1, "⟨": 1, ")": -1, "]": -1, "}": -1, "⟩": -1}
    for i in range(header_idx, len(lines)):
        line = lines[i]
        j = 0
        while j < len(line):
            ch = line[j]
            if line.startswith("--", j):
                break
            if ch in pairs:
                depth += pairs[ch]
            elif depth == 0 and line.startswith(":=", j):
                return i, j + 2
            elif depth == 0 and re.match(r"\bwhere\b", line[j:]) and (j == 0 or not line[j - 1].isalnum()):
                return i, j + 5
            elif depth == 0 and i > header_idx and j == len(line) - len(line.lstrip()) and ch == "|":
                return i, j
            j += 1
    return None


def technique_of(role, proof, proof_lines, toks):
    p = proof.strip()
    if role in ("function", "type", "type_or_pred", "predicate", "construction", "notation",
                "instance") and not p.startswith("by"):
        if role == "construction" and re.search(r"\bwhere\b|⟨|Equiv\.mk|ofBijective|\{ *toFun", p):
            return "construction"
        return "data"
    if re.fullmatch(r"(by\s+)?(rfl|Iff\.rfl|HEq\.rfl|trivial|Eq\.refl _|by decide)", p) or p in ("rfl", "⟨⟩"):
        return "rfl"
    if not p.startswith("by") and "by " not in p[:4]:
        return "term" if proof_lines <= 6 else "construction" if re.search(r"\bwhere\b|^⟨|fun ", p) else "term"
    c = collections.Counter(toks)
    n = sum(c.values()) or 1
    if proof_lines <= 2 and len(toks) <= 3 and any(
            t in c for t in ("simp", "simpa", "omega", "decide", "norm_num", "linarith", "nlinarith",
                             "positivity", "ring", "aesop", "grind", "tauto", "fun_prop", "measurability",
                             "continuity", "bound", "field_simp", "ring_nf", "exact_mod_cast", "norm_cast")):
        return "automation"
    if c["induction"]:
        return "induction"
    cases = c["cases"] + c["rcases"] + c["fin_cases"] + c["interval_cases"] + c["match"] + c["split"] + \
        c["split_ifs"] + c["by_cases"] + c["obtain"] * 0.3
    calc = c["calc"] * 3 + c["gcongr"] + c["nlinarith"] + c["linarith"] * 0.5 + c["positivity"] * 0.5
    rew = c["rw"] + c["simp"] + c["simp_all"] + c["simpa"] + c["dsimp"] + c["erw"] + c["rwa"] + c["nth_rewrite"]
    cons = c["refine"] + c["constructor"] + c["use"] + c["exact"] * 0.2 + c["ext"]
    if proof_lines > 40:
        return "structured"
    scores = {"case_analysis": cases * 1.5, "calc_bound": calc * 1.2, "rewriting": rew, "construction": cons}
    best = max(scores, key=scores.get)
    if scores[best] / n < 0.25 or scores[best] < 1:
        return "short_tactic" if proof_lines <= 8 else "mixed"
    return best


def humanize(name):
    last = name.split(".")[-1]
    s = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", last).replace("_", " ")
    return s.lower()


def short_const(c):
    p = c.split(".")
    return ".".join(p[-2:]) if len(p) >= 2 else c


DOMAIN_SHORT = {"probability": "probability", "asymptotics": "asymptotics", "analysis": "analysis",
                "linear_algebra": "linear algebra", "polynomial": "polynomials", "sums_cards": "finite sums",
                "combinatorial": "combinatorial encodings", "order_arith": "arithmetic",
                "structural": "project structure"}
ROLE_SHORT = {"field": "Field","eq": "Identity", "le": "Bound", "iff": "Characterization", "exists": "Existence",
              "injective": "Injectivity/bijectivity", "prop": "Property", "construction": "Construction",
              "function": "Definition", "predicate": "Predicate", "type": "Type", "notation": "Notation",
              "instance": "Instance"}
TECH_SHORT = {"rfl": "by rfl", "term": "term-mode from existing lemmas", "automation": "by one automation call",
              "rewriting": "by rewriting", "case_analysis": "by case analysis", "induction": "by induction",
              "calc_bound": "by a calculation/bound chain", "construction": "by explicit construction",
              "structured": "long structured proof", "mixed": "mixed tactic proof",
              "short_tactic": "short tactic proof", "data": ""}


def describe(rec, docstring, key_lemmas):
    if docstring:
        s = re.sub(r"\s+", " ", docstring).strip()
        m = re.match(r"(.+?[.!?])(\s|$)", s)
        s = m.group(1) if m else s
        return s if len(s) <= 220 else s[:217] + "..."
    what = humanize(rec["name"])
    dom = DOMAIN_SHORT[rec["domain"]]
    if rec["kind"] == "theorem":
        uses = f"; uses {', '.join(key_lemmas[:3])}" if key_lemmas else ""
        return (f"{ROLE_SHORT[rec['role']]} ({dom}): {what}. "
                f"{TECH_SHORT[rec['technique']].capitalize()}, {rec['proof_lines']} lines{uses}.")
    return f"{ROLE_SHORT[rec['role']]} ({dom}): {what}."


def main():
    decls = [json.loads(l) for l in open("refactor/decls.jsonl")]
    file_cache = {}
    project_names = {d["name"] for d in decls}
    theorem_names = {d["name"] for d in decls if d["kind"] == "theorem"}
    recs = []
    for d in decls:
        path = d["module"].replace(".", "/") + ".lean"
        if path not in file_cache:
            file_cache[path] = open(path, encoding="utf-8").read().split("\n")
        L = file_cache[path]
        lines = L[d["start"] - 1:d["stop"]]
        header = next((i for i, l in enumerate(lines) if DECL_RE.match(l)), None)
        doc = None
        if lines and lines[0].lstrip().startswith("/--"):
            end = next((i for i, l in enumerate(lines) if "-/" in l), 0)
            doc = " ".join(lines[:end + 1]).strip()
            doc = doc[doc.index("/--") + 3:doc.rindex("-/")] if "-/" in doc else doc
        split = split_statement(lines, header) if header is not None else None
        if split:
            si, col = split
            statement = "\n".join(lines[header:si] + [lines[si][:col]])
            proof = "\n".join([lines[si][col:]] + lines[si + 1:])
            proof_lines = (len(lines) - si - 1) + (1 if lines[si][col:].strip() else 0)
            stmt_lines = si - header + 1
        else:
            statement, proof, proof_lines, stmt_lines = "\n".join(lines[header or 0:]), "", 0, len(lines)
        proof_clean = strip_comments(proof)
        toks = [t for t in re.findall(r"(?<![\w.'])([a-z_][a-z_']*)(?![\w'])", proof_clean) if t in TACTIC_SET]
        role = role_of(d)
        if role == "type_or_pred":
            role = "type" if re.search(r"\bstructure\b|\binductive\b|:\s*Type", statement) or \
                re.search(r"^\s*(?:@\[[^\]]*\]\s*)*(?:\w+ )*(structure|inductive|class|abbrev)\b",
                          statement) or "Sort" not in d["head"] else "predicate"
            if re.search(r":\s*Prop\b", statement):
                role = "predicate"
        if d["kind"] == "inductive":
            role = "type"
        if d["head"] == "Lean.ParserDescr" or d["name"].split(".")[-1].startswith("term"):
            if d["head"] == "Lean.ParserDescr":
                role = "notation"
        elif header is not None and re.match(r"^\s*(?:@\[[^\]]*\]\s*)*(?:\w+ )*instance\b", lines[header]):
            role = "instance"
        consts = d["type_consts"]
        domain = domain_of(consts)
        tech = technique_of(role, proof_clean, proof_lines, toks)
        body_proj = [c for c in d["body_consts"] if c in project_names and c != d["name"]]
        ranked = collections.Counter(body_proj).most_common()
        key = [short_const(c) for c, _ in ranked if c in theorem_names][:5]
        key += [short_const(c) for c, _ in ranked if c not in theorem_names][:5 - len(key)]
        rec = {
            "id": len(recs), "name": d["name"], "private": d.get("private", False),
            "module": d["module"], "file": path, "start": d["start"], "stop": d["stop"],
            "lines": d["stop"] - d["start"] + 1, "statement_lines": stmt_lines, "proof_lines": proof_lines,
            "kind": d["kind"], "role": role, "domain": domain, "technique": tech,
            "head": d["head"], "binders": d["binders"],
            "tactics": dict(collections.Counter(toks).most_common()),
            "key_lemmas": key, "has_docstring": doc is not None,
            "statement": re.sub(r"\s+", " ", strip_comments(statement)).strip()[:400],
        }
        rec["description"] = describe(rec, doc, key)
        rec["_features"] = feature_bag(d, toks, statement, proof_clean)
        recs.append(rec)
    inductives = collections.defaultdict(list)
    for r in recs:
        if r["kind"] == "inductive":
            inductives[r["module"]].append(r)
    for r in recs:
        if r["kind"] == "inductive":
            continue
        for st in inductives[r["module"]]:
            if st["start"] <= r["start"] and r["stop"] <= st["stop"]:
                r["part_of"] = st["name"]
                r["role"], r["technique"] = "field", "data"
                r["description"] = f"Field of `{st['name'].split('.')[-1]}`: {humanize(r['name'])}."
                break
    cluster(recs)
    for r in recs:
        del r["_features"]
        r["nearest"]["id"] = r.pop("_nn")["id"]
    with open("refactor/catalog.jsonl", "w") as o:
        for r in recs:
            o.write(json.dumps(r, ensure_ascii=False) + "\n")
    groups = collections.defaultdict(list)
    for r in recs:
        if r["role"] not in ("field", "notation"):
            groups[r["twins"]].append(r)
    twins = []
    for key, ms in groups.items():
        if len(ms) < 2:
            continue
        pot = sum(m["proof_lines"] for m in ms) - max(m["proof_lines"] for m in ms)
        twins.append({"group": key, "size": len(ms), "merge_potential_lines": pot,
                      "files": sorted({m["file"] for m in ms}),
                      "members": [{"id": m["id"], "name": m["name"], "file": m["file"], "start": m["start"],
                                   "proof_lines": m["proof_lines"]} for m in ms]})
    twins.sort(key=lambda t: -t["merge_potential_lines"])
    with open("refactor/twins.json", "w") as o:
        json.dump(twins, o, ensure_ascii=False, indent=1)
    tree = build_tree(recs)
    with open("refactor/taxonomy.json", "w") as o:
        json.dump(tree, o, ensure_ascii=False, indent=1)
    print(f"{len(recs)} declarations; {sum(r['lines'] for r in recs)} lines", file=sys.stderr)


IDENT = re.compile(r"[A-Za-z_][\w'.]*")


def feature_bag(d, toks, statement, proof):
    """Weighted bag of features used for the data-driven levels (L4, L5)."""
    f = collections.Counter()
    for c in d["body_consts"]:
        f["b:" + short_const(c)] += 1
    for c in d["type_consts"]:
        f["t:" + short_const(c)] += 1
    for a, b in zip(toks, toks[1:]):
        f[f"g:{a}>{b}"] += 1
    for t in toks:
        f["k:" + t] += 0.5
    words = [w for w in IDENT.findall(proof) if w not in TACTIC_SET]
    for w in words:
        f["w:" + w.split(".")[-1]] += 0.3
    f["len:" + str(min(8, int(math.log2(1 + len(proof.split("\n"))))))] += 2
    return f


def cluster(recs):
    groups = collections.defaultdict(list)
    for r in recs:
        groups[(r["role"], r["domain"], r["technique"])].append(r)
    for key, members in groups.items():
        if len(members) > MAX_BUCKET:
            sub = collections.defaultdict(list)
            for r in members:
                sub[r["module"].split(".")[0] + "." + (r["module"].split(".") + ["", ""])[1]].append(r)
            parts = list(sub.values())
        else:
            parts = [members]
        fam_base = 0
        for part in parts:
            labels4, labels5 = cluster_part(part)
            for r, a, b in zip(part, labels4, labels5):
                r["family"] = f"{key[0]}/{key[1]}/{key[2]}/F{fam_base + a}"
                r["twins"] = f"{r['family']}/T{b}"
            fam_base += (max(labels4) if len(labels4) else 0) + 1


def cluster_part(part):
    n = len(part)
    if n == 1:
        part[0]["nearest"] = {"id": None, "name": None, "similarity": 0.0}
        part[0]["_nn"] = {"id": None}
        return [0], [0]
    vocab = {}
    rows, cols, vals = [], [], []
    df = collections.Counter()
    for r in part:
        df.update(r["_features"].keys())
    for i, r in enumerate(part):
        for k, v in r["_features"].items():
            if df[k] == n and n > 2:
                continue
            j = vocab.setdefault(k, len(vocab))
            rows.append(i)
            cols.append(j)
            vals.append((1 + math.log(v)) * math.log((1 + n) / (1 + df[k])) if v > 0 else 0)
    X = csr_matrix((vals, (rows, cols)), shape=(n, max(1, len(vocab))))
    norms = np.sqrt(np.asarray(X.multiply(X).sum(axis=1)).ravel())
    norms[norms == 0] = 1
    X = csr_matrix(X.multiply(1 / norms[:, None]))
    S = (X @ X.T).toarray()
    np.clip(S, 0, 1, out=S)
    Dm = 1 - S
    iu = np.triu_indices(n, 1)
    condensed = Dm[iu]
    Z = linkage(condensed, method="average")
    l4 = fcluster(Z, FAMILY_CUT, criterion="distance") - 1
    l5 = np.zeros(n, dtype=int)
    for fam in np.unique(l4):
        idx = np.where(l4 == fam)[0]
        if len(idx) == 1:
            continue
        sub = Dm[np.ix_(idx, idx)][np.triu_indices(len(idx), 1)]
        l5[idx] = fcluster(linkage(sub, method="average"), TWIN_CUT, criterion="distance") - 1
    for i, r in enumerate(part):
        r["_sim"] = S[i]
    # record each declaration's nearest neighbour inside the part (useful for merge candidates)
    np.fill_diagonal(S, -1)
    nn = S.argmax(axis=1)
    for i, r in enumerate(part):
        r["nearest"] = {"id": None, "name": part[nn[i]]["name"], "similarity": round(float(S[i, nn[i]]), 3)}
        r["_nn"] = part[nn[i]]
        del r["_sim"]
    return list(l4), list(l5)


def label_for(members, k=4):
    """Distinctive label from the most common body constants and tactics."""
    c = collections.Counter()
    for r in members:
        c.update(set(r["key_lemmas"]))
    t = collections.Counter()
    for r in members:
        t.update(set(r["tactics"]))
    lem = [x for x, _ in c.most_common(k)]
    tac = [x for x, _ in t.most_common(3)]
    words = collections.Counter()
    for r in members:
        words.update(set(humanize(r["name"]).split()))
    common = [w for w, n in words.most_common(6) if n >= max(2, len(members) // 2) and len(w) > 2]
    return {"name_words": common, "key_lemmas": lem, "tactics": tac}


def build_tree(recs):
    root = {"id": "all", "label": "all declarations", "children": {}}

    def node(parent, key, label):
        ch = parent["children"]
        if key not in ch:
            ch[key] = {"id": (parent["id"] + "/" + key) if parent["id"] != "all" else key,
                       "label": label, "children": {}}
        return ch[key]

    for r in recs:
        n1 = node(root, r["role"], ROLE_DESC.get(r["role"], r["role"]))
        n2 = node(n1, r["domain"], DOMAIN_DESC[r["domain"]])
        n3 = node(n2, r["technique"], TECH_DESC[r["technique"]])
        fam = r["family"].split("/")[-1]
        n4 = node(n3, fam, None)
        tw = r["twins"].split("/")[-1]
        n5 = node(n4, tw, None)
        n5.setdefault("members", []).append(r["id"])

    by_id = {r["id"]: r for r in recs}

    def finish(n, depth):
        kids = list(n["children"].values())
        for k in kids:
            finish(k, depth + 1)
        mem = n.get("members", []) + [m for k in kids for m in k["_all"]]
        n["_all"] = mem
        n["count"] = len(mem)
        n["lines"] = sum(by_id[m]["lines"] for m in mem if "part_of" not in by_id[m])
        n["proof_lines"] = sum(by_id[m]["proof_lines"] for m in mem)
        if depth >= 4:
            ms = [by_id[m] for m in mem]
            n["label"] = label_for(ms)
            # crude merge potential: proof lines beyond the largest member
            n["merge_potential_lines"] = n["proof_lines"] - max(by_id[m]["proof_lines"] for m in mem)
        kids.sort(key=lambda k: -k["lines"])
        n["children"] = kids
        if not kids:
            del n["children"]

    finish(root, 0)

    def strip(n):
        del n["_all"]
        for k in n.get("children", []):
            strip(k)
    strip(root)
    root["levels"] = ["L1 role", "L2 domain", "L3 technique", "L4 family", "L5 twins"]
    return root


if __name__ == "__main__":
    main()
