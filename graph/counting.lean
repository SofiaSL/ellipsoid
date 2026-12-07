import quantitative.scalars
import graph.finite.fin_two
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Counting decorated derivations by total size

A binary-tree encoding gives a degree-independent exponential bound for the
number of ordered derivations below a decorated-size cutoff, and hence for sums
of exponentially bounded coefficients over them.
-/

open scoped BigOperators

namespace EllipsoidFitting.Graph

open Quantitative

namespace DerivationCode

def unary : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => .node () .nil (unary n)

@[simp] theorem unary_numNodes (n : ℕ) : (unary n).numNodes = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unary, BinaryTree.numNodes, ih]

def forest : List (BinaryTree Unit) → BinaryTree Unit
  | [] => .nil
  | t :: ts => .node () t (forest ts)

def encode : DerivationTree → BinaryTree Unit
  | .node l ts => .node () (unary l) (forest (ts.map encode))

mutual
  def decode : BinaryTree Unit → DerivationTree
    | .nil => .node 0 []
    | .node _ l r => .node l.numNodes (decodeForest r)
  def decodeForest : BinaryTree Unit → List DerivationTree
    | .nil => []
    | .node _ l r => decode l :: decodeForest r
end

theorem decodeForest_forest (ts : List (BinaryTree Unit)) :
    decodeForest (forest ts) = ts.map decode := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [forest, decodeForest, ih]

theorem decode_encode (t : DerivationTree) : decode (encode t) = t := by
  match t with
  | .node l ts =>
    simp only [encode, decode, unary_numNodes, decodeForest_forest, List.map_map,
      Function.comp_def]
    congr 1
    calc
      ts.map (fun u => decode (encode u)) = ts.map id := by
        apply List.map_congr_left
        intro u hu
        exact decode_encode u
      _ = ts := List.map_id ts
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

theorem forest_numNodes (ts : List (BinaryTree Unit)) :
    (forest ts).numNodes = (ts.map (fun t => t.numNodes + 1)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [forest, BinaryTree.numNodes, ih]; omega

/-- The code has at most twice as many nodes as the decorated derivation. -/
theorem encode_numNodes_le (t : DerivationTree) : (encode t).numNodes + 1 ≤ 2 * t.cost := by
  match t with
  | .node l ts =>
    have hs : (ts.map (fun t => (encode t).numNodes + 1)).sum ≤
        (ts.map (fun t => 2 * t.cost)).sum := by
      apply List.sum_le_sum
      intro i hi
      exact encode_numNodes_le i
    have he : (ts.map (fun t => 2 * t.cost)).sum = 2 * (ts.map DerivationTree.cost).sum :=
      List.sum_map_mul_left ts DerivationTree.cost 2
    simp only [encode, BinaryTree.numNodes, unary_numNodes, forest_numNodes,
      List.map_map, Function.comp_def, DerivationTree.cost_node]
    rw [he] at hs
    omega
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hi

noncomputable def codesUpTo (N : ℕ) : Finset (BinaryTree Unit) :=
  (Finset.range (N + 1)).biUnion BinaryTree.treesOfNumNodesEq

theorem mem_codesUpTo {N : ℕ} {t : BinaryTree Unit} : t ∈ codesUpTo N ↔ t.numNodes ≤ N := by
  classical
  simp only [codesUpTo, Finset.mem_biUnion, Finset.mem_range, BinaryTree.mem_treesOfNumNodesEq]
  constructor
  · rintro ⟨n, hn, he⟩
    omega
  · intro h
    exact ⟨t.numNodes, by omega, rfl⟩

/-- The full finite set of derivations below the size cutoff, independently of
any depth or degree bound. -/
noncomputable def treesUpTo (S : ℕ) : Finset DerivationTree := by
  classical
  exact ((codesUpTo (2 * S)).image decode).filter (fun t => t.cost ≤ S)

@[simp] theorem mem_treesUpTo (S : ℕ) (t : DerivationTree) :
    t ∈ treesUpTo S ↔ t.cost ≤ S := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨encode t, ?_, decode_encode t⟩, ht⟩
    apply mem_codesUpTo.mpr
    have h := encode_numNodes_le t
    omega

end DerivationCode
end EllipsoidFitting.Graph
