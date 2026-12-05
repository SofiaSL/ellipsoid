import graph.vertical.initial.rooted.weight_bound
import graph.routes
import graph.vertical.initial.global.pairing
import graph.vertical.initial.fresh.survival
import graph.vertical.initial.rooted.trace_directions

/-!
# Structural inflation

Source-circle classes confined to one actual copy
-/

/-! ## `singleton_circle_debt` -/

section

/-! # Source-circle classes confined to one actual copy

The locality test permits the same-copy outer labels to coincide with the
source circle. Every old incidence must then contract to that copy's root.
An internal source circle has two old slots but at most one available root
factor, so only a source endpoint can be confined. Two endpoint debts in one
copy contradict the actual horizontal endpoint nonincidence theorem.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport
open FreshBoundaryPairContractions

theorem horizontal_source_regularColumns {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    τ.RegularColumns := by
  obtain ⟨j,hj,ts,hp,rfl⟩ := hτ
  apply FramedShape.chain_regularColumns
  · intro h
    have hh := congrArg List.length h
    simp only [List.length_ofFn,List.length_nil] at hh
    omega
  · intro σ hσ
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hσ
    exact Cactus.encode_regularColumns (ts b)

theorem source_circle_has_positive_incidence {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (e : Fin (τ.interior+2)) : ∃ q : Fin τ.squares,0 < τ.edge q e := by
  have hreg := horizontal_source_regularColumns hτ e
  by_contra h
  have hz (q : Fin τ.squares) : τ.edge q e=0 :=
    Nat.eq_zero_of_not_pos (fun hq => h ⟨q,hq⟩)
  have hc : τ.column e=0 := by
    unfold FramedShape.column
    apply Finset.sum_eq_zero
    intro q _
    simpa [FramedShape.value,q.isLt,e.isLt] using hz q
  rw [hc] at hreg
  split_ifs at hreg
  omega

abbrev SourceCircleSlots (τ : FramedShape) (e : Fin (τ.interior+2)) :=
  Σ q : Fin τ.squares,Fin (τ.edge q e)

def sourceCircleSlot {K : ℕ} (τ : Fin K → FramedShape) (k : Fin K → Fin 5)
    (b : Fin K) (e : Fin ((τ b).interior+2)) (x : SourceCircleSlots (τ b) e) :
    GlobalSlots (copyDegree τ k) :=
  ⟨⟨b,Sum.inl (x.1,e)⟩,x.2⟩

theorem sourceCircleSlot_injective {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (b : Fin K) (e : Fin ((τ b).interior+2)) :
    Function.Injective (sourceCircleSlot τ k b e) := by
  intro x y h
  have hq : x.1=y.1 :=
    congrArg Prod.fst (Sum.inl.inj (eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst h)).2))
  rcases x with ⟨q,r⟩
  rcases y with ⟨q',s⟩
  change q=q' at hq
  subst q'
  have hr : r=s := Fin.ext (congrArg (fun z : GlobalSlots (copyDegree τ k) => z.2.val) h)
  cases hr
  rfl

/-- Only mates of the OLD slots at this physical circle must remain in the
copy. This applies to a minimal quotient even if the numerical kernel later
identifies its class with additional classes in other copies. -/
def CircleMatesLocal {K d m : ℕ} (τ : Fin K → FramedShape) (k : Fin K → Fin 5)
    (a : Fin K → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : Fin K → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (b : Fin K) (e : Fin ((τ b).interior+2)) : Prop :=
  ∀ x : SourceCircleSlots (τ b) e,(W.val.val (sourceCircleSlot τ k b e x)).1.1=b

theorem local_old_circle_mates_root {K d m : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (a : Fin K → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : Fin K → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (b : Fin K) (e : Fin ((τ b).interior+2))
    (hlocal : CircleMatesLocal τ k a s c i j W b e)
    (x : SourceCircleSlots (τ b) e) :
    ∃ z : RootAddresses (k b),
      W.val.val (sourceCircleSlot τ k b e x)=rootSlot τ k b z.1 z.2 :=
  source_row_mate_is_root_of_same_copy τ k a s c i j W b x.1 ⟨e,x.2⟩ (hlocal x)

theorem local_old_circle_sample {K d m : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (a : Fin K → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : Fin K → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (b : Fin K) (e : Fin ((τ b).interior+2))
    (hlocal : CircleMatesLocal τ k a s c i j W b e)
    (x : SourceCircleSlots (τ b) e) : s b x.1=a b := by
  obtain ⟨z,hz⟩ := local_old_circle_mates_root τ k a s c i j W b e hlocal x
  have hh := congrArg Prod.fst (W.property (sourceCircleSlot τ k b e x))
  rw [hz] at hh
  rcases z with ⟨u,r⟩
  fin_cases u <;> exact hh.symm

private theorem root_coordinate_unique_at_internal {d m : ℕ} (τ : FramedShape)
    (a : Fin m) (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) (hij : i ≠ j)
    (e : Fin (τ.interior+2)) (heL : e ≠ τ.toShape.left) (heR : e ≠ τ.toShape.right)
    (u v : Fin 4) (hu : (extraCoordinate τ a c i j u).2=c e)
    (hv : (extraCoordinate τ a c i j v).2=c e) : u=v := by
  have hL : c τ.toShape.left ≠ c e := fun h => heL (c.injective h).symm
  have hR : c τ.toShape.right ≠ c e := fun h => heR (c.injective h).symm
  fin_cases u <;> fin_cases v <;> simp_all [extraCoordinate]

/-- A local source-circle class can only be an endpoint debt of sector0.
This includes mixed moments and permits same-copy outer coincidences. -/
theorem local_source_circle_is_repeated_boundary {K d m : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (a : Fin K → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : Fin K → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hij : ∀ b,i b ≠ j b)
    (hmarked : ∀ b,Marked (τ b) (k b) (a b) (s b) (c b) (i b) (j b))
    (b : Fin K) (e : Fin ((τ b).interior+2))
    (hlocal : CircleMatesLocal τ k a s c i j W b e) :
    k b=0 ∧ (e=(τ b).toShape.left ∨ e=(τ b).toShape.right) ∧
      ∃ q : Fin (τ b).squares,s b q=a b ∧ 0 < (τ b).edge q e := by
  obtain ⟨q,hq⟩ := source_circle_has_positive_incidence (hshape b) e
  let x : SourceCircleSlots (τ b) e := ⟨q,⟨0,hq⟩⟩
  have hs := local_old_circle_sample τ k a s c i j W b e hlocal x
  have hk : k b=0 := by
    by_contra hk
    have hm := hmarked b
    unfold Marked at hm
    rw [ite_eq_right hk] at hm
    split_ifs at hm <;> exact hm.1 ⟨q,hs⟩
  refine ⟨hk,?_,q,hs,hq⟩
  by_contra he
  have heL : e ≠ (τ b).toShape.left := fun h => he (Or.inl h)
  have heR : e ≠ (τ b).toShape.right := fun h => he (Or.inr h)
  have hsub : Subsingleton (SourceCircleSlots (τ b) e) := by
    constructor
    intro x y
    obtain ⟨u,hu⟩ := local_old_circle_mates_root τ k a s c i j W b e hlocal x
    obtain ⟨v,hv⟩ := local_old_circle_mates_root τ k a s c i j W b e hlocal y
    have huc := congrArg Prod.snd (W.property (sourceCircleSlot τ k b e x))
    have hvc := congrArg Prod.snd (W.property (sourceCircleSlot τ k b e y))
    rw [hu] at huc
    rw [hv] at hvc
    have huv : u.1=v.1 := root_coordinate_unique_at_internal (τ b) (a b) (c b)
      (i b) (j b) (hij b) e heL heR u.1 v.1 huc hvc
    have huval : u.2.val=0 := by
      have hh : u.2.val<1 := by simpa [extraDegree,hk] using u.2.isLt
      omega
    have hvval : v.2.val=0 := by
      have hh : v.2.val<1 := by simpa [extraDegree,hk] using v.2.isLt
      omega
    have hroot : rootSlot τ k b u.1 u.2=rootSlot τ k b v.1 v.2 := by
      rcases u with ⟨u,r⟩
      rcases v with ⟨v,t⟩
      change u=v at huv
      subst v
      have hrt : r=t := Fin.ext (huval.trans hvval.symm)
      cases hrt
      rfl
    exact sourceCircleSlot_injective τ k b e (W.val.val.injective (hu.trans (hroot.trans hv.symm)))
  have hcard : Fintype.card (SourceCircleSlots (τ b) e) ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr hsub
  have hcardcol : Fintype.card (SourceCircleSlots (τ b) e)=(τ b).column e := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    unfold FramedShape.column
    apply Finset.sum_congr rfl
    intro q _
    simp [FramedShape.value,q.isLt,e.isLt]
  have hreg := horizontal_source_regularColumns (hshape b) e
  have he2 : ¬e.val<2 := by
    intro hh
    have hz : e.val=0 ∨ e.val=1 := by omega
    rcases hz with hh | hh
    · exact heL (Fin.ext hh)
    · exact heR (Fin.ext hh)
  rw [hcardcol,hreg,ite_eq_right he2,ite_eq_left e.isLt] at hcard
  omega

theorem local_source_circles_same_copy_eq {K d m : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (a : Fin K → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : Fin K → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hij : ∀ b,i b ≠ j b)
    (hmarked : ∀ b,Marked (τ b) (k b) (a b) (s b) (c b) (i b) (j b))
    (b : Fin K) (e f : Fin ((τ b).interior+2))
    (he : CircleMatesLocal τ k a s c i j W b e)
    (hf : CircleMatesLocal τ k a s c i j W b f) : e=f := by
  obtain ⟨_,heB,q,hq,hqe⟩ := local_source_circle_is_repeated_boundary
    τ k a s c i j W hshape hij hmarked b e he
  obtain ⟨_,hfB,r,hr,hrf⟩ := local_source_circle_is_repeated_boundary
    τ k a s c i j W hshape hij hmarked b f hf
  have hqr : q=r := (s b).injective (hq.trans hr.symm)
  subst r
  rcases ChildTransport.row_endpoint_nonincidence (hshape b) q with hL | hR
  · have heR : e=(τ b).toShape.right := heB.resolve_left (fun h => by subst e;change 0 < (τ b).edge q 0 at hqe;omega)
    have hfR : f=(τ b).toShape.right := hfB.resolve_left (fun h => by subst f;change 0 < (τ b).edge q 0 at hrf;omega)
    exact heR.trans hfR.symm
  · have heL : e=(τ b).toShape.left := heB.resolve_right (fun h => by subst e;change 0 < (τ b).edge q 1 at hqe;omega)
    have hfL : f=(τ b).toShape.left := hfB.resolve_right (fun h => by subst f;change 0 < (τ b).edge q 1 at hrf;omega)
    exact heL.trans hfL.symm

end EllipsoidFitting.Graph.InitialRootedWick

end
