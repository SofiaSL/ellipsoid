import graph.offdiag.gram.literal.traversal_counts
import Mathlib.Data.Nat.ModEq
import graph.offdiag.gram.exact_finite_trace_split

/-!
# Degree budget

This module collects the following parts, each in its own section:

- `interval_walk`: The full original cyclic trace as a literal damaged-graph walk
- `degree_budget`: Exact degree budget at actual core attachments
-/

/-! ## `interval_walk` -/

section

/-! # The full original cyclic trace as a literal damaged-graph walk

Every Gram edge produces its actual sample/block/sample two-step walk,
including removed incidences. Rotation retains the original four factor
colors. The full endpoint fiber, not independent interval budgets, bounds
every incidence traversal by two.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

@[simp] theorem gramChronologicalEdgeAt_zero {k : ℕ} (hk : 0 < k) (a : Fin k) :
    gramChronologicalEdgeAt hk a 0=a := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

@[simp] theorem gramChronologicalEdgeAt_next {k : ℕ} (hk : 0 < k) (a : Fin k) (n : ℕ) :
    nextIndex (gramChronologicalEdgeAt hk a n)=gramChronologicalEdgeAt hk a (n+1) := by
  apply Fin.ext
  change (((a.val+n)%k)+1)%k=(a.val+(n+1))%k
  rw [Nat.mod_add_mod]
  congr 1

@[simp] theorem gramChronologicalEdgeAt_period {k : ℕ} (hk : 0 < k) (a : Fin k) :
    gramChronologicalEdgeAt hk a k=a := by
  apply Fin.ext
  simp only [gramChronologicalEdgeAt,Fin.val_mk,Nat.add_mod,Nat.mod_self,Nat.add_zero,
    Nat.mod_eq_of_lt a.isLt]

theorem gramChronologicalEdgeAt_injective {k : ℕ} (hk : 0 < k) (a : Fin k) :
    Function.Injective (fun t : Fin k => gramChronologicalEdgeAt hk a t.val) := by
  intro s t h
  have hm := congrArg Fin.val h
  change Nat.ModEq k (a.val+s.val) (a.val+t.val) at hm
  have ht := Nat.ModEq.add_left_cancel' a.val hm
  change s.val%k=t.val%k at ht
  rw [Nat.mod_eq_of_lt s.isLt,Nat.mod_eq_of_lt t.isLt] at ht
  exact Fin.ext ht

noncomputable def gramChronologicalIndexEquiv {k : ℕ} (hk : 0 < k) (a : Fin k) :
    Fin k ≃ Fin k :=
  Equiv.ofBijective (fun t : Fin k => gramChronologicalEdgeAt hk a t.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨gramChronologicalEdgeAt_injective hk a,rfl⟩)

/-- Rotation does not repeat any original port before a full revolution. -/
theorem gramChronologicalPorts_nodup_rotated {k : ℕ} (hk : 0 < k)
    (a : Fin k) (n : ℕ) (hn : n ≤ k) :
    (gramChronologicalPorts hk a n).Nodup := by
  have hb : ((List.range n)×ˢ([0,1] : List (Fin 2))).Nodup :=
    List.nodup_range.product (by decide)
  apply hb.map_on
  intro x hx y hy hxy
  have hxt := List.mem_range.mp (List.mem_product.mp hx).1
  have hyt := List.mem_range.mp (List.mem_product.mp hy).1
  have hv := congrArg (fun z : GramSampleEndpoint k => z.1.val) hxy
  change Nat.ModEq k (a.val+x.1) (a.val+y.1) at hv
  have hc := Nat.ModEq.add_left_cancel' a.val hv
  change x.1%k=y.1%k at hc
  rw [Nat.mod_eq_of_lt (by omega : x.1 < k),
    Nat.mod_eq_of_lt (by omega : y.1 < k)] at hc
  have hs : x.2=y.2 := congrArg (fun z : GramSampleEndpoint k => z.2) hxy
  exact Prod.ext hc hs

theorem rotated_count_map_eq_filter_card {A B : Type*}
    [DecidableEq A] [DecidableEq B] (l : List A) (hl : l.Nodup) (f : A → B) (y : B) :
    (l.map f).count y=(l.toFinset.filter (fun x => f x=y)).card := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hl
    by_cases hy : f a=y <;> simp [hy,ha,ih hn,Finset.filter_insert]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `degree_budget` -/

section

/-! # Exact degree budget at actual core attachments

The degree here is in the retained induced CORE. Full-graph hanging corner
excursions are not charged as separate core metadata or discarded.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance attachmentDegreeQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
end EllipsoidFitting.Graph.CompressedLiftGram

end
