import graph.vertical.root.pair.linear.interval_maximal
import graph.vertical.root.pair.chronological
import graph.vertical.root.pair.gram.normal_trace_circles
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Prod
import graph.vertical.root.pair.survival
import graph.pointed_label_gluing
import graph.wick.copy_partition
import graph.offdiag.gram.fresh.sample
import graph.offdiag.gram.fresh.sample_restriction
import graph.vertical.root.pair.generated.continuation_ledger
import graph.offdiag.gram.one_edge_loop
import graph.vertical.root.pair.deleted.row_paths
import graph.offdiag.gram.restricted.gap
import graph.vertical.root.pair.free.interval_local_pattern
import graph.vertical.root.pair.free.interval_chronology
import graph.offdiag.gram.opened
import graph.offdiag.gram.gap_array_source_values

/-!
# Gap builder

This module collects the following parts, each in its own section:

- `leading_raw_arrays`: Actual raw insertion of every independent leading gap array. The native all-M array stores only actual leading words and their lengths. Heads are inserted at descending original gap positions. Empty M
- `leading_numeric_arrays`: The independent native gap family has a genuine numerical decoder. Its only local data are the supplied leading words and their root-removed row/proper coordinate labels. Every output is an actual adm
- `gap_lookup`: Computed gap lookup and extensionality for the native all-leading array. The head occupies the last original gap; lower gaps are read recursively. No lengths or words are stored a second time.
- `gap_builder`: The native array is exactly its computed chronological family of leading words with the proved total length. The builder adds no second address, order, length vector or reconstruction field.
-/

/-! ## `leading_raw_arrays` -/

section

/-! Actual raw insertion of every independent leading gap array.
The native all-M array stores only actual leading words and their lengths.
Heads are inserted at descending original gap positions. Empty M0 is the
identity. This defines the true raw decoder, without presuming canonical
maximal-parser stability or joint array injectivity.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open ProtectedFreeEar

omit [Fintype B] in
abbrev IndependentLeadingGapArray (r n : ℕ) := GramRestrictedGapArray r n (fun _ => false)

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `leading_numeric_arrays` -/

section

/-! The independent native gap family has a genuine numerical decoder.
Its only local data are the supplied leading words and their root-removed
row/proper coordinate labels. Every output is an actual admissible mixed
word and retains the literal original source data. No parser, residual
or inverse assumption is built into the family or decoder. -/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open ProtectedFreeEar

def LeadingWordLabels (d m : ℕ) : (t : ℕ) → GramRootedLeadingWord t → Type
  | 0,_ => Unit
  | t+1,C => RootedIntervalLabels C.val.1 C.val.2.val (by omega) d m

def IndependentLeadingGapLabels (d m : ℕ) :
    (r n : ℕ) → IndependentLeadingGapArray r n → Type
  | 0,0,_ => Unit
  | 0,_n+1,C => Empty.elim C
  | r+1,n,C => LeadingWordLabels d m C.1.val C.2.1 ×
      IndependentLeadingGapLabels d m r (n-C.1.val) C.2.2

@[instance_reducible] noncomputable def leadingWordLabelsFintype (d m t : ℕ) (C : GramRootedLeadingWord t) :
    Fintype (LeadingWordLabels d m t C) := by
  cases t with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ t =>
    change Fintype (RootedIntervalLabels C.val.1 C.val.2.val (by omega) d m)
    exact Fintype.ofFinite _

attribute [instance] leadingWordLabelsFintype

@[instance_reducible] noncomputable def independentLeadingGapLabelsFintype (d m : ℕ) :
    (r n : ℕ) → (C : IndependentLeadingGapArray r n) → Fintype (IndependentLeadingGapLabels d m r n C)
  | 0,0,_ => inferInstanceAs (Fintype Unit)
  | 0,n+1,C => Empty.elim C
  | r+1,n,C => by
    change Fintype (LeadingWordLabels d m C.1.val C.2.1 ×
      IndependentLeadingGapLabels d m r (n-C.1.val) C.2.2)
    exact @instFintypeProd _ _ (leadingWordLabelsFintype d m C.1.val C.2.1)
      (independentLeadingGapLabelsFintype d m r (n-C.1.val) C.2.2)

attribute [instance] independentLeadingGapLabelsFintype

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `gap_lookup` -/

section

/-! Computed gap lookup and extensionality for the native all-leading
array. The head occupies the last original gap; lower gaps are read
recursively. No lengths or words are stored a second time. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
open CompressedLiftGram

noncomputable def independentLeadingGapLookup : {r n : ℕ}→ IndependentLeadingGapArray r n→
    Fin r→(Σt : ℕ,GramRootedLeadingWord t)
  | 0,_,_,j=>Fin.elim0 j
  | _r+1,n,A,j=>Fin.lastCases ⟨A.1.val,A.2.1⟩
      (fun i=>independentLeadingGapLookup (n:=n-A.1.val) A.2.2 i) j

theorem independentLeadingGapLookup_last {r n : ℕ} (A : IndependentLeadingGapArray (r+1) n) :
    independentLeadingGapLookup A (Fin.last r)=⟨A.1.val,A.2.1⟩:=by
  simp only [independentLeadingGapLookup,Fin.lastCases_last]

theorem independentLeadingGapLookup_castSucc {r n : ℕ} (A : IndependentLeadingGapArray (r+1) n)
    (j : Fin r) : independentLeadingGapLookup A j.castSucc=independentLeadingGapLookup A.2.2 j:=by
  simp only [independentLeadingGapLookup,Fin.lastCases_castSucc]

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval

end

/-! ## `gap_builder` -/

section

/-! The native array is exactly its computed chronological family of
leading words with the proved total length. The builder adds no second
address, order, length vector or reconstruction field. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
open CompressedLiftGram

noncomputable def independentLeadingGapBuild : (r n : ℕ) →
    (F : Fin r → Σt : ℕ,GramRootedLeadingWord t) →
    (∑j,(F j).1)=n → IndependentLeadingGapArray r n
  | 0,n,F,h => by
    have hn : n=0 := by simpa using h.symm
    subst n
    exact ()
  | r+1,n,F,h =>
    let q:=(F (Fin.last r)).1
    have hs : (∑j : Fin r,(F j.castSucc).1)+q=n := by
      rw [Fin.sum_univ_castSucc] at h
      exact h
    ⟨⟨q,by omega⟩,(F (Fin.last r)).2,
      independentLeadingGapBuild r (n-q) (fun j=>F j.castSucc) (by omega)⟩

theorem independentLeadingGapLookup_sum {r n : ℕ} (A : IndependentLeadingGapArray r n) :
    (∑j,(independentLeadingGapLookup A j).1)=n := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => exact Empty.elim A
  | succ r ih =>
    have hlast:=congrArg Sigma.fst (independentLeadingGapLookup_last A)
    have hsum : (∑j : Fin r,(independentLeadingGapLookup A j.castSucc).1)=
        ∑j : Fin r,(independentLeadingGapLookup A.2.2 j).1 := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg Sigma.fst (independentLeadingGapLookup_castSucc A j)
    calc
      (∑j,(independentLeadingGapLookup A j).1)=
          (∑j : Fin r,(independentLeadingGapLookup A j.castSucc).1)+
            (independentLeadingGapLookup A (Fin.last r)).1 := Fin.sum_univ_castSucc _
      _=(∑j : Fin r,(independentLeadingGapLookup A.2.2 j).1)+A.1.val :=
        congrArg₂ (fun x y : ℕ=>x+y) hsum hlast
      _=n := by
        have ht:=ih (n:=n-A.1.val) A.2.2
        have h:=A.1.isLt
        omega

theorem independentLeadingGapLookup_build (r n : ℕ)
    (F : Fin r → Σt : ℕ,GramRootedLeadingWord t) (h : (∑j,(F j).1)=n) :
    ∀j,independentLeadingGapLookup (independentLeadingGapBuild r n F h) j=F j := by
  induction r generalizing n with
  | zero => intro j;exact Fin.elim0 j
  | succ r ih =>
    intro j
    refine Fin.lastCases ?_ (fun a=>?_) j
    · exact (independentLeadingGapLookup_last (independentLeadingGapBuild (r+1) n F h)).trans (by rfl)
    · exact (independentLeadingGapLookup_castSucc (independentLeadingGapBuild (r+1) n F h) a).trans
        (ih (n-(F (Fin.last r)).1) (fun a=>F a.castSucc) (by
          have hs:=h
          rw [Fin.sum_univ_castSucc] at hs
          omega) a)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval

end
