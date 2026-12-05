import graph.polynomial.horizontal.chain_factorials
import graph.polynomial.horizontal.native_support
import graph.polynomial.horizontal.fourier_contraction
import quantitative.polynomial
import graph.polynomial.spectral_escape
import graph.polynomial.horizontal.group_degrees

/-!
# Profile

This module collects the following parts, each in its own section:

- `profile_count`: Counting exceptional row and column profiles in the eight physical groups
- `profile_placements`: Physical placement of an exceptional incidence profile
- `profile_scalar`: Dimension gain in the eight-table estimate
- `profile_kernel`: The fixed-profile fourth moment for source and complete tail kernels
- `profile_sum`: Covering labeled fourth-moment terms by counted exceptional profiles
-/

/-! ## `profile_count` -/

section

/-! # Counting exceptional row and column profiles in the eight physical groups

Each exceptional column in one source or tail stores at most two slots.
Two optional row labels suffice to recover that complete column, including
multiplicity two at a single row. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins

abbrev ProfileGroup := Fin 4 × Bool

/-- A column on the exceptional rows, with its actual total degree bound. -/
abbrev ProfileColumn (A : Type) [Fintype A] :=
  {v : A → Fin 3 // (∑ i, (v i).val) ≤ 2}

private theorem exists_column_code {A : Type} [Fintype A] (v : ProfileColumn A) :
    ∃ code : Fin 2 → Option A, ∀ i,
      (Finset.univ.filter (fun k => code k=some i)).card = (v.val i).val := by
  let V := Σ i, Fin (v.val i).val
  have hV : Fintype.card V ≤ 2 := by simpa [V,Fintype.card_sigma] using v.property
  let e : V ↪ Fin 2 := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hV)
  let f := fun a : V => some a.1
  let code := Function.extend e f (fun _ => none)
  have happly (a : V) : code (e a) = some a.1 := e.injective.extend_apply _ _ a
  refine ⟨code,fun i => ?_⟩
  let b : Fin (v.val i).val ↪ Fin 2 :=
    ⟨fun j => e ⟨i,j⟩,fun _ _ he => eq_of_heq ((Sigma.mk.inj (e.injective he)).2)⟩
  have he : Finset.univ.filter (fun k => code k=some i) = Finset.univ.map b := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro hk
      by_cases hr : ∃ a, e a=k
      · obtain ⟨⟨a,j⟩,rfl⟩ := hr
        rw [happly] at hk
        cases Option.some.inj hk
        exact ⟨j,rfl⟩
      · have hh : code k = none := Function.extend_apply' _ _ _ hr
        rw [hh] at hk
        cases hk
    · rintro ⟨j,rfl⟩
      exact happly ⟨i,j⟩
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem profileColumn_card (A : Type) [Fintype A] :
    Nat.card (ProfileColumn A) ≤ (Fintype.card A+1)^2 := by
  choose code h using exists_column_code (A:=A)
  have hi : Function.Injective code := by
    intro x y he
    apply Subtype.ext
    funext i
    apply Fin.ext
    rw [←h x i,←h y i,he]
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_option,Fintype.card_fin] using
    Nat.card_le_card_of_injective code hi

/-- Symbolic incidences of numbered exceptional labels with the eight
groups. Row and column numbers need no physical realizations yet. -/
structure PinMembership (r c : ℕ) where
  rows : Fin r → Finset ProfileGroup
  cols : Fin c → Finset ProfileGroup
deriving DecidableEq, Fintype

abbrev PinMembership.Rows {r c : ℕ} (M : PinMembership r c) (u : ProfileGroup) := {i // u ∈ M.rows i}
abbrev PinMembership.Cols {r c : ℕ} (M : PinMembership r c) (u : ProfileGroup) := {j // u ∈ M.cols j}

abbrev ExceptionalTables {r c : ℕ} (M : PinMembership r c) :=
  ∀ u, M.Cols u → ProfileColumn (M.Rows u)

theorem pinMembership_card (r c : ℕ) : Nat.card (PinMembership r c) = 256^(r+c) := by
  let e : PinMembership r c ≃ (Fin r → Finset ProfileGroup) × (Fin c → Finset ProfileGroup) :=
    ⟨fun M => ⟨M.rows,M.cols⟩,fun q => ⟨q.1,q.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_finset,Fintype.card_fin,Fintype.card_fin,pow_add]
  norm_num [ProfileGroup]

open OriginalEstimatesProof ActualMixedCollision Quantitative

/-- A full quotient column of one source or complete tail contains at most
two slots, including those at the internal joins of consecutive tree factors. -/
theorem chainTableColumn_sum_le_two {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (CorePhysical.Shapes ts)} {centered flip : Fin 4 → Bool}
    (h : recoveredPatternSector ts centered flip p) (u : ProfileGroup) (t : Quotient p.circle) :
    (∑ s : Quotient p.square, chainTableDegree flip (s,t) u) ≤ 2 := by
  let F := fun s : Quotient p.square => ChainCoordinateSlots flip u s t
  have hcell (s : Quotient p.square) : chainTableDegree flip (s,t) u = Nat.card (F s) :=
    Nat.card_congr (chainTableSlotEquiv flip (s,t) u)
  simp_rw [hcell]
  rw [←Nat.card_sigma]
  let A := {a : FourierSlotOccurrence (CorePhysical.Shapes ts) //
    chainSlotGroup flip a = u ∧ chainColumn (p:=p) a=t}
  let f : (Σ s, F s) → A := fun z => ⟨z.2.val,z.2.property.1,z.2.property.2.2⟩
  have hf : Function.Injective f := by
    rintro ⟨s,⟨a,ha⟩⟩ ⟨s',⟨b,hb⟩⟩ he
    have hh : a=b := congrArg (fun v : A => v.val) he
    subst b
    have hs : s=s' := ha.2.1.symm.trans hb.2.1
    subst s'
    rfl
  exact (Nat.card_le_card_of_injective f hf).trans (recoveredPatternSector_group_column_slots_le_two h u t)

/-- Restricting the original quotient tables to any list of distinct pinned
rows and columns gives an element of the counted symbolic inventory. -/
noncomputable def nativeExceptionalTables {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
    {p : TraceOverlapPattern (CorePhysical.Shapes ts)} {centered flip : Fin 4 → Bool}
    (h : recoveredPatternSector ts centered flip p) {r c : ℕ} (M : PinMembership r c)
    (rows : Fin r ↪ Quotient p.square) (cols : Fin c ↪ Quotient p.circle) : ExceptionalTables M := by
  intro u j
  let f (i : M.Rows u) : Fin 3 :=
    ⟨chainTableDegree flip (rows i.val,cols j.val) u,Nat.lt_succ_of_le (chainTableDegree_le_two h _ _)⟩
  refine ⟨f,?_⟩
  have hh := chainTableColumn_sum_le_two h u (cols j.val)
  let e : M.Rows u ↪ Quotient p.square := ⟨fun i => rows i.val,fun _ _ he => Subtype.ext (rows.injective he)⟩
  apply le_trans _ hh
  change (∑ i, (fun s => chainTableDegree flip (s,cols j.val) u) (e i)) ≤ _
  apply le_trans (b:=∑ s ∈ Finset.univ.map e, chainTableDegree flip (s,cols j.val) u)
  · rw [Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map e)) (fun _ _ _ => Nat.zero_le _)

end EllipsoidFitting.Graph.HorizontalPins

end

/-! ## `profile_placements` -/

section

/-! # Physical placement of an exceptional incidence profile -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins

namespace PinMembership
variable {r c d m : ℕ} (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d)

noncomputable def rowPin (u : ProfileGroup) : Fin (Fintype.card (M.Rows u)) ↪ Fin m :=
  ((Fintype.equivFin (M.Rows u)).symm.toEmbedding.trans (Function.Embedding.subtype _)).trans rs

noncomputable def colPin (u : ProfileGroup) : Fin (Fintype.card (M.Cols u)) ↪ Fin d :=
  ((Fintype.equivFin (M.Cols u)).symm.toEmbedding.trans (Function.Embedding.subtype _)).trans cs

@[simp] theorem rowPin_apply (u : ProfileGroup) (i) :
    M.rowPin rs u i = rs ((Fintype.equivFin (M.Rows u)).symm i).val := rfl
@[simp] theorem colPin_apply (u : ProfileGroup) (i) :
    M.colPin cs u i = cs ((Fintype.equivFin (M.Cols u)).symm i).val := rfl

/-- Extend the sparse row data in each exceptional column by zero on the
rest of the physical Fourier array. -/
noncomputable def placeTables (T : ExceptionalTables M) (u : ProfileGroup) : FourierIndex d m :=
  fun x y => if hx : ∃ i : M.Rows u, rs i.val=x then
    if hy : ∃ j : M.Cols u, cs j.val=y then (T u hy.choose).val hx.choose else 0
  else 0

theorem placeTables_on (T : ExceptionalTables M) (u : ProfileGroup) (i : M.Rows u) (j : M.Cols u) :
    M.placeTables rs cs T u (rs i.val) (cs j.val) = (T u j).val i := by
  let hx : ∃ k : M.Rows u, rs k.val=rs i.val := ⟨i,rfl⟩
  let hy : ∃ k : M.Cols u, cs k.val=cs j.val := ⟨j,rfl⟩
  unfold placeTables
  rw [dite_eq_left hx,dite_eq_left hy,show hx.choose=i from Subtype.ext (rs.injective hx.choose_spec),
    show hy.choose=j from Subtype.ext (cs.injective hy.choose_spec)]

end PinMembership
end EllipsoidFitting.Graph.HorizontalPins

end

/-! ## `profile_scalar` -/

section

/-! # Dimension gain in the eight-table estimate

The exact incidence surplus cancels the physical row and column placements.
All dependence on the number of exceptional profiles is paid before summing
over the dimension deficit. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins

private theorem pin_count_choices (z : ℕ) : 6*z+19 ≤ 32^(z+1) := by
  induction z with
  | zero => decide
  | succ z ih =>
    rw [pow_succ]
    omega

end EllipsoidFitting.Graph.HorizontalPins

end

/-! ## `profile_kernel` -/

section

/-! # The fixed-profile fourth moment for source and complete tail kernels -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof

def groupLength (n : ℕ) (u : ProfileGroup) := if u.2 then 1 else n+1

theorem groupLength_pos (n : ℕ) (u : ProfileGroup) : 0< groupLength n u := by
  unfold groupLength; split <;> omega

noncomputable abbrev eightKernel (f : DerivationTree →₀ ℝ) (n : ℕ) {d m : ℕ} (u : ProfileGroup) :=
  horizontalWordKernel (d:=d) (m:=m) f (groupLength_pos n u)

theorem eightKernel_nonneg {d m : ℕ} (f : DerivationTree →₀ ℝ) (n : ℕ) (u : ProfileGroup)
    (F : FourierIndex d m) : 0 ≤ eightKernel f n u F := by
  rw [eightKernel,horizontalWordKernel,←labeledWord_kernel (groupLength_pos n u) F]
  exact Finset.sum_nonneg fun z _ => by
    split <;> first | exact mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _) | exact le_rfl

end EllipsoidFitting.Graph.HorizontalPins

end

/-! ## `profile_sum` -/

section

/-! # Covering labeled fourth-moment terms by counted exceptional profiles -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof

abbrev ProfileSpace (z m d : ℕ) :=
  Σ r : Fin (6*z+19), Σ c : Fin (6*z+19), Σ M : PinMembership r.val c.val,
    ((Fin r.val ↪ Fin m) × (Fin c.val ↪ Fin d)) × ExceptionalTables M

abbrev rowCount {r c : ℕ} (M : PinMembership r c) (u : ProfileGroup) := Fintype.card (M.Rows u)
abbrev colCount {r c : ℕ} (M : PinMembership r c) (u : ProfileGroup) := Fintype.card (M.Cols u)

structure Valid {r c : ℕ} (M : PinMembership r c) (N z : ℕ) : Prop where
  rows : ∀ u, rowCount M u ≤ N
  cols : ∀ u, colCount M u ≤ N
  surplus : 2*(∑ u,rowCount M u)+(∑ u,colCount M u)=4*r+2*c+2*z+6
  incidences : 2*(∑ u,rowCount M u)+(∑ u,colCount M u) ≤ 6*z+18
  pins : r+c ≤ 6*z+18

def ProfileFits {z m d : ℕ} (N : ℕ) (P : ProfileSpace z m d) (F : ProfileGroup → FourierIndex d m) : Prop :=
  let M := P.2.2.1
  let pl := P.2.2.2.1
  Valid M N z ∧ ∃ X : HorizontalNetwork.Edge ProfileGroup → FourierIndex d m, ∀ u,
    Fits (M.rowPin pl.1) (M.colPin pl.2) (M.placeTables pl.1 pl.2 P.2.2.2.2)
      (fun v => 1+4*rowCount M v+2*colCount M v) u (F u) (HorizontalNetwork.row ProfileGroup X u)

noncomputable def sectorWeight {n d m : ℕ} {C flip : Fin 4 → Bool} {f : DerivationTree →₀ ℝ}
    (l : HorizontalLabeledSector (n:=n) f C flip d m) : ℝ :=
  (∏ a, |f (l.1 a).val|) * ∏ u, Real.sqrt (fourierWeight (recoveredSectorTables l u))

theorem sectorWeight_nonneg {n d m : ℕ} {C flip : Fin 4 → Bool} {f : DerivationTree →₀ ℝ}
    (l : HorizontalLabeledSector (n:=n) f C flip d m) : 0 ≤ sectorWeight l := by
  dsimp only [sectorWeight]; positivity

private theorem exact_sector_kernel {n d m : ℕ} (f : DerivationTree →₀ ℝ) (C flip : Fin 4 → Bool)
    (F : ProfileGroup → FourierIndex d m) :
    (∑ l : HorizontalLabeledSector (n:=n) f C flip d m,
      if recoveredSectorTables l=F then sectorWeight l else 0) ≤ ∏ u, eightKernel f n u (F u) := by
  have hh := recoveredSector_exact_table_mass_le (n:=n) (f:=f) (centered:=C) (flip:=flip) F
  convert hh using 1
  · apply Finset.sum_congr rfl
    intro l _
    dsimp only [sectorWeight]
    split <;> simp_all only
  · rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.prod_bool]
    rfl

/-- Positive mass of any collection of prescribed physical table tuples. -/
theorem sector_mass_by_tables {n d m : ℕ} (f : DerivationTree →₀ ℝ) (C flip : Fin 4 → Bool)
    (H : (ProfileGroup → FourierIndex d m) → Prop) :
    (∑ l : HorizontalLabeledSector (n:=n) f C flip d m,
      if H (recoveredSectorTables l) then sectorWeight l else 0) ≤
    ∑ F, if H F then ∏ u, eightKernel f n u (F u) else 0 := by
  let L := HorizontalLabeledSector (n:=n) f C flip d m
  let v := fun (F : ProfileGroup → FourierIndex d m) (l : L) =>
    if H F then (if recoveredSectorTables l=F then sectorWeight l else 0) else 0
  have hs (l : L) : (if H (recoveredSectorTables l) then sectorWeight l else 0) = ∑ F,v F l := by
    rw [Finset.sum_eq_single (recoveredSectorTables l)]
    · simp [v]
    · intro F _ hF; simp [v,Ne.symm hF]
    · simp
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro F _
  by_cases h : H F
  · simp only [v,h,ite_true]
    exact exact_sector_kernel f C flip F
  · simp [v,h]

/-- Positive finite sums are bounded by any cover of the summands. -/
theorem sum_le_cover {A I : Type} [Fintype A] [Fintype I] (g : A → Prop) (cover : I → A → Prop)
    (w : A → ℝ) (hw : ∀ a, 0≤ w a) (hc : ∀ a, g a → ∃ i, cover i a) :
    (∑ a, if g a then w a else 0) ≤ ∑ i, ∑ a, if cover i a then w a else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  have hn (i : I) : 0 ≤ (if cover i a then w a else 0) := by split <;> simp [hw]
  split
  next h =>
    obtain ⟨i,hi⟩ := hc a h
    simpa only [hi,ite_true] using Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ i)
  next => exact Finset.sum_nonneg fun i _ => hn i

end EllipsoidFitting.Graph.HorizontalPins

end
