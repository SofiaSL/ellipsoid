import graph.polynomial.horizontal.chain
import graph.polynomial.horizontal.chain_pairs
import graph.cut.partition
import graph.overlap.rough_count
import graph.exceptional.square_excess

/-!
# Chain factorials

This module collects the following parts, each in its own section:

- `chain_cuts`: Components of the physical source and tail graphs after exceptional labels are removed
- `chain_factorials`: Factorial normalization of Wick multiplicities for eight native horizontal graphs
-/

/-! ## `chain_cuts` -/

section

/-! # Components of the physical source and tail graphs after exceptional labels are removed

A group vertex is a quotient row or column tagged by its occurrence in the
source or tail of one copy. Adjacencies are witnessed by original Fourier slots. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical
variable {c n : ℕ} {ts : Fin (c*(n+2)) → DerivationTree}
variable {p : TraceOverlapPattern (Shapes ts)}

abbrev ChainGroupVertex (flip : Fin c → Bool) (u : Fin c × Bool) :=
  {x : ChainVertex p // u ∈ chainVertexGroups flip x}

def ChainGroupAdjacent (flip : Fin c → Bool) (u : Fin c × Bool)
    (x y : ChainGroupVertex (p:=p) flip u) : Prop :=
  ∃ a, chainSlotGroup flip a = u ∧
    ((x.val = .inl (chainRow a) ∧ y.val = .inr (chainColumn a)) ∨
     (y.val = .inl (chainRow a) ∧ x.val = .inr (chainColumn a)))

theorem chainGroupAdjacent_symm (flip : Fin c → Bool) (u : Fin c × Bool) :
    ∀ ⦃x y⦄, ChainGroupAdjacent (p:=p) flip u x y → ChainGroupAdjacent flip u y x := by
  rintro x y ⟨a,ha,h⟩
  exact ⟨a,ha,h.symm⟩

private def liftVertex {flip : Fin c → Bool} {u : Fin c × Bool} (i : Fin (c*(n+2)))
    (hg : horizontalChainGroup flip i = u) :
    (Shapes ts i).Vertex → ChainGroupVertex (p:=p) flip u
  | .inl r => ⟨.inl (Quotient.mk p.square ⟨i,r⟩),(mem_vertexGroups ..).mpr ⟨_,rfl,hg⟩⟩
  | .inr t => ⟨.inr (Quotient.mk p.circle ⟨i,t⟩),(mem_vertexGroups ..).mpr ⟨_,rfl,hg⟩⟩

private theorem lift_adjacent {flip : Fin c → Bool} {u : Fin c × Bool} (i : Fin (c*(n+2)))
    (hg : horizontalChainGroup flip i = u) {x y : (Shapes ts i).Vertex}
    (h : (Shapes ts i).Adjacent x y) :
    ChainGroupAdjacent flip u (liftVertex (p:=p) i hg x) (liftVertex i hg y) := by
  cases x with
  | inl r =>
    cases y with
    | inl s => exact False.elim h
    | inr t => exact ⟨⟨⟨i,r,t⟩,⟨0,Nat.pos_of_ne_zero h⟩⟩,hg,Or.inl ⟨rfl,rfl⟩⟩
  | inr t =>
    cases y with
    | inr v => exact False.elim h
    | inl r => exact ⟨⟨⟨i,r,t⟩,⟨0,Nat.pos_of_ne_zero h⟩⟩,hg,Or.inr ⟨rfl,rfl⟩⟩

private theorem block_reach {flip : Fin c → Bool} {u : Fin c × Bool} (i : Fin (c*(n+2)))
    (hg : horizontalChainGroup flip i = u) (x : (Shapes ts i).Vertex) :
    Relation.ReflTransGen (ChainGroupAdjacent flip u)
      (liftVertex (p:=p) i hg (.inr (Shapes ts i).left)) (liftVertex i hg x) := by
  have hp := CactusSeparatorProof.encode_connected (ts i) x
  induction hp with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (lift_adjacent i hg h)

private def startPosition (n : ℕ) (rev source : Bool) : Fin (n+2) :=
  ⟨if source then (if rev then n+1 else 0) else (if rev then 0 else 1),by split <;> split <;> omega⟩

private theorem group_at {n c : ℕ} (flip : Fin c → Bool) (i : Fin c) (j : Fin (n+2)) :
    horizontalChainGroup flip (finProdFinEquiv (i,j)) =
      (i,decide (if flip i then j.val=n+1 else j.val=0)) := by
  unfold horizontalChainGroup
  simp only [Equiv.symm_apply_apply]
  cases flip i
  · simp only [Bool.false_eq_true,ite_false]
    congr 2
    exact propext (Fin.ext_iff)
  · simp only [ite_true]
    congr 2
    apply propext
    rw [Fin.ext_iff]
    change n+2-(j.val+1)=0 ↔ j.val=n+1
    have := j.isLt
    omega

private theorem start_group (flip : Fin c → Bool) (u : Fin c × Bool) :
    horizontalChainGroup (n:=n) flip (finProdFinEquiv (u.1,startPosition n (flip u.1) u.2)) = u := by
  obtain ⟨i,b⟩ := u
  rw [group_at]
  cases b <;> cases flip i <;> simp [startPosition]

private theorem interval_group (flip : Fin c → Bool) {i : Fin c} {j : Fin (n+2)} {b : Bool}
    (h : horizontalChainGroup flip (finProdFinEquiv (i,j)) = (i,b)) :
    (startPosition n (flip i) b).val ≤ j.val ∧
      ∀ z : Fin (n+2), (startPosition n (flip i) b).val ≤ z.val → z.val ≤ j.val →
        horizontalChainGroup flip (finProdFinEquiv (i,z)) = (i,b) := by
  rw [group_at] at h
  simp_rw [group_at]
  cases b <;> cases hrev : flip i <;>
    simp [hrev,startPosition] at h ⊢ <;>
    (try constructor) <;> intros <;> (try omega) <;> simp only [Fin.ext_iff,Fin.val_zero,Fin.le_def] at * <;> omega

private theorem before_block_reach (flip : Fin c → Bool) (u : Fin c × Bool)
    (j : Fin (n+2)) (hj : horizontalChainGroup flip (finProdFinEquiv (u.1,j))=u) :
    let first := finProdFinEquiv (u.1,startPosition n (flip u.1) u.2)
    let last := finProdFinEquiv (u.1,j)
    Relation.ReflTransGen (ChainGroupAdjacent flip u)
      (liftVertex (p:=p) first (start_group flip u) (.inr (Shapes ts first).left))
      (liftVertex last hj (.inr (Shapes ts last).left)) := by
  obtain ⟨i,b⟩ := u
  let first := startPosition n (flip i) b
  have hi := interval_group flip hj
  obtain ⟨j,hjlt⟩ := j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases he : j=first.val
    · have h : (⟨j,hjlt⟩ : Fin (n+2)) = first := Fin.ext he
      have hh : (liftVertex (p:=p) _ (start_group flip (i,b)) (.inr (Shapes ts _).left)) =
          liftVertex _ hj (.inr (Shapes ts _).left) := by
        apply Subtype.ext
        exact congrArg (fun l : Fin (n+2) => Sum.inr (Quotient.mk p.circle
          ⟨finProdFinEquiv (i,l),(Shapes ts _).left⟩)) h.symm
      dsimp only
      rw [hh]
    · have hfirst : first.val ≤ j := hi.1
      have hj0 : 0< j := by omega
      let z : Fin (n+2) := ⟨j-1,by omega⟩
      have hzg : horizontalChainGroup flip (finProdFinEquiv (i,z)) = (i,b) :=
        hi.2 z (show first.val ≤ j-1 by omega) (Nat.sub_le _ _)
      have hbefore := ih z.val (by dsimp [z]; omega) z.isLt hzg (interval_group flip hzg)
      let iz := finProdFinEquiv (i,z)
      have step := block_reach (p:=p) iz hzg (.inr (Shapes ts iz).right)
      apply (hbefore.trans step).trans
      have hnext : nextIndex iz = finProdFinEquiv (i,(⟨j,hjlt⟩ : Fin (n+2))) := by
        have hz : z.val+1 < n+2 := by dsimp [z]; omega
        rw [show nextIndex iz = _ from successor_in_copy i z hz]
        congr 2
        apply Fin.ext
        dsimp [z]; omega
      have heq := Quotient.sound (p.trace_boundary iz)
      rw [hnext] at heq
      have hh : liftVertex (p:=p) iz hzg (.inr (Shapes ts iz).right) =
          liftVertex _ hj (.inr (Shapes ts _).left) := Subtype.ext (congrArg Sum.inr heq)
      dsimp only
      rw [hh]

theorem chainGroup_connected (flip : Fin c → Bool) (u : Fin c × Bool) :
    ∃ root : ChainGroupVertex (p:=p) flip u,
      ∀ x, Relation.ReflTransGen (ChainGroupAdjacent flip u) root x := by
  let i := finProdFinEquiv (u.1,startPosition n (flip u.1) u.2)
  refine ⟨liftVertex i (start_group flip u) (.inr (Shapes ts i).left),?_⟩
  have aux (k : Fin (c*(n+2))) (hk : horizontalChainGroup flip k=u) (x : (Shapes ts k).Vertex) :
      Relation.ReflTransGen (ChainGroupAdjacent flip u)
        (liftVertex (p:=p) i (start_group flip u) (.inr (Shapes ts i).left))
        (liftVertex k hk x) := by
    obtain ⟨⟨a,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    have ha := congrArg Prod.fst (group_at flip a j |>.symm.trans hk)
    change a=u.1 at ha
    subst a
    exact (before_block_reach flip u j hk).trans (block_reach _ hk x)
  rintro ⟨(s|t),hx⟩
  · obtain ⟨⟨k,a⟩,rfl,hk⟩ := (mem_vertexGroups ..).mp hx
    exact aux k hk (.inl a)
  · obtain ⟨⟨k,a⟩,rfl,hk⟩ := (mem_vertexGroups ..).mp hx
    exact aux k hk (.inr a)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `chain_factorials` -/

section

/-! # Factorial normalization of Wick multiplicities for eight native horizontal graphs

The table at a group and a quotient coordinate counts the original Fourier
slots on that coordinate. Within a group and a coordinate these slots all
belong to the same original Hermite factor. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical
variable {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree}
variable {p : TraceOverlapPattern (Shapes ts)}
variable {flip centered : Fin 4 → Bool}

private abbrev coordColor (flip : Fin 4 → Bool) (q : OverlapCoordinate p)
    (a : CoordinateSlots p q.1 q.2) := horizontalChainGroup flip a.1.1

/-- Physical Fourier degree at one quotient row/column within a single
source or complete tail. -/
noncomputable def chainTableDegree (flip : Fin 4 → Bool) (q : OverlapCoordinate p) (u : Fin 4 × Bool) : ℕ :=
  Nat.card {a : CoordinateSlots p q.1 q.2 // coordColor flip q a = u}

private theorem coord_matches (q : OverlapCoordinate p) (a : CoordinateSlots p q.1 q.2) :
    overlapCoordinateOf p a.1 = q := by
  have hh := a.2.isLt
  unfold overlapCoordinateDegree at hh
  split_ifs at hh with h
  · exact h
  · omega

private theorem coord_group_iff (h : recoveredPatternSector ts centered flip p)
    (q : OverlapCoordinate p) (a b : CoordinateSlots p q.1 q.2) :
    a.1 = b.1 ↔ coordColor flip q a = coordColor flip q b := by
  constructor
  · exact congrArg fun w : OverlapIncidence (Shapes ts) => horizontalChainGroup flip w.1
  · intro hg
    have ha := Prod.ext_iff.mp (coord_matches q a)
    have hb := Prod.ext_iff.mp (coord_matches q b)
    obtain ⟨⟨i,r,c⟩,v⟩ := a
    obtain ⟨⟨j,s,t⟩,w⟩ := b
    have hr := recoveredPatternSector_chain_row h ⟨i,r⟩ ⟨j,s⟩ hg (ha.1.trans hb.1.symm)
    cases hr
    have hc := p.circle_injective i c t (Quotient.exact (ha.2.trans hb.2.symm))
    cases hc
    rfl

private theorem coord_membership (q : OverlapCoordinate p) (a : CoordinateSlots p q.1 q.2) :
    coordColor flip q a ∈ chainVertexGroups flip (.inl q.1 : ChainVertex p) ∧
    coordColor flip q a ∈ chainVertexGroups flip (.inr q.2 : ChainVertex p) := by
  have hh := Prod.ext_iff.mp (coord_matches q a)
  exact ⟨(mem_vertexGroups ..).mpr ⟨_,hh.1,rfl⟩,(mem_vertexGroups ..).mpr ⟨_,hh.2,rfl⟩⟩

private theorem regular_cover (h : recoveredPatternSector ts centered flip p)
    (W : OverlapWickWitness p) (q : OverlapCoordinate p)
    (hreg : (chainVertexGroups flip (.inl q.1 : ChainVertex p)).card ≤ 2 ∨
      (chainVertexGroups flip (.inr q.2 : ChainVertex p)).card ≤ 2) :
    ∃ u v : Fin 4 × Bool, u ≠ v ∧ ∀ a, coordColor flip q a = u ∨ coordColor flip q a = v := by
  cases isEmpty_or_nonempty (CoordinateSlots p q.1 q.2) with
  | inl he => exact ⟨(0,false),(0,true),by decide,fun a => (he.false a).elim⟩
  | inr hn =>
    obtain ⟨a⟩ := hn
    let b := (W q).val a
    let u := coordColor flip q a
    let v := coordColor flip q b
    have huv : u ≠ v := fun e => (W q).property.2 a ((coord_group_iff h q a b).mpr e).symm
    refine ⟨u,v,huv,fun z => ?_⟩
    have aux (S : Finset (Fin 4 × Bool)) (hu : u∈S) (hv : v∈S) (hz : coordColor flip q z ∈ S)
        (hs : S.card ≤ 2) : coordColor flip q z = u ∨ coordColor flip q z = v := by
      have hS : ({u,v} : Finset (Fin 4 × Bool)) = S :=
        Finset.eq_of_subset_of_card_le (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
          (by simpa only [Finset.card_pair huv] using hs)
      simpa only [←hS,Finset.mem_insert,Finset.mem_singleton] using hz
    exact hreg.elim
      (aux _ (coord_membership q a).1 (coord_membership q b).1 (coord_membership q z).1)
      (aux _ (coord_membership q a).2 (coord_membership q b).2 (coord_membership q z).2)

/-- With one regular endpoint the local Wick multiplicity is exactly the
geometric mean of the eight physical table factorials, written without
square roots. Empty coordinate fibers are included. -/
theorem chain_regular_coordinate_factorial (h : recoveredPatternSector ts centered flip p)
    (W : OverlapWickWitness p) (q : OverlapCoordinate p)
    (hreg : (chainVertexGroups flip (.inl q.1 : ChainVertex p)).card ≤ 2 ∨
      (chainVertexGroups flip (.inr q.2 : ChainVertex p)).card ≤ 2) :
    (overlapCoordinateContractions p q)^2 = ∏ u, (chainTableDegree flip q u).factorial := by
  let color := coordColor flip q
  let A := fun u => {a : CoordinateSlots p q.1 q.2 // color a = u}
  obtain ⟨u,v,huv,hcover⟩ := regular_cover h W q hreg
  let e := (Wick.recolorEquiv (fun a : CoordinateSlots p q.1 q.2 => a.1) color
    (coord_group_iff h q)).trans (Wick.twoFiberPairingEquiv color u v huv hcover)
  let w : A u ≃ A v := e (W q)
  have he : overlapCoordinateContractions p q = (chainTableDegree flip q u).factorial := by
    have hh := Nat.card_congr (e.trans (Equiv.equivCongr (Equiv.refl (A u)) w.symm))
    exact hh.trans Nat.card_perm
  have hv : chainTableDegree flip q v = chainTableDegree flip q u := Nat.card_congr w.symm
  have hsupport (z : Fin 4 × Bool) (hz : z ∉ ({u,v} : Finset _)) : chainTableDegree flip q z = 0 := by
    have : IsEmpty (A z) := ⟨fun a => hz (by
      have he := a.property
      change coordColor flip q a.val=z at he
      rw [←he]
      simpa using hcover a.val)⟩
    exact Nat.card_of_isEmpty
  have hprod := Finset.prod_subset (f:=fun z => (chainTableDegree flip q z).factorial)
    (Finset.subset_univ ({u,v} : Finset _)) (fun z _ hz => by rw [hsupport z hz]; rfl)
  rw [←hprod,Finset.prod_pair huv,hv,he,pow_two]

/-- The quotient table entry counts exactly the corresponding original
Fourier slots of the indicated source or complete tail. -/
noncomputable def chainTableSlotEquiv (flip : Fin 4 → Bool) (q : OverlapCoordinate p) (u : Fin 4 × Bool) :
    {a : CoordinateSlots p q.1 q.2 // coordColor flip q a = u} ≃
      ChainCoordinateSlots flip u q.1 q.2 where
  toFun x := by
    let a := x.val
    have he := coord_matches q a
    have hw := a.2.isLt
    change a.2.val < (if overlapCoordinateOf p a.1 = q then _ else 0) at hw
    rw [ite_eq_left he] at hw
    exact ⟨⟨a.1,⟨a.2.val,hw⟩⟩,x.property,(Prod.ext_iff.mp he).1,(Prod.ext_iff.mp he).2⟩
  invFun x := by
    have he : overlapCoordinateOf p x.val.1 = q := Prod.ext x.property.2.1 x.property.2.2
    exact ⟨⟨x.val.1,⟨x.val.2.val,by
      change x.val.2.val < (if overlapCoordinateOf p x.val.1=q then _ else 0)
      rw [ite_eq_left he]
      exact x.val.2.isLt⟩⟩,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem chainTableDegree_le_two (h : recoveredPatternSector ts centered flip p)
    (q : OverlapCoordinate p) (u : Fin 4 × Bool) : chainTableDegree flip q u ≤ 2 := by
  have hf : Nat.card (ChainCoordinateSlots flip u q.1 q.2) ≤
      Nat.card {a : FourierSlotOccurrence (Shapes ts) //
        chainSlotGroup flip a=u ∧ chainColumn (p:=p) a=q.2} := by
    let f := fun x : ChainCoordinateSlots flip u q.1 q.2 =>
      (⟨x.val,x.property.1,x.property.2.2⟩ : {a : FourierSlotOccurrence (Shapes ts) //
        chainSlotGroup flip a=u ∧ chainColumn (p:=p) a=q.2})
    exact Nat.card_le_card_of_injective f fun _ _ he => Subtype.ext
      (congrArg (fun z : {a : FourierSlotOccurrence (Shapes ts) //
        chainSlotGroup flip a=u ∧ chainColumn (p:=p) a=q.2} => z.val) he)
  exact (Nat.card_congr (chainTableSlotEquiv flip q u)).le.trans
    (hf.trans (recoveredPatternSector_group_column_slots_le_two h u q.2))

theorem sum_chainTableDegree_eq_total (q : OverlapCoordinate p) :
    overlapCoordinateTotal p q = ∑ u, chainTableDegree flip q u := by
  have he := Nat.card_congr (Equiv.sigmaFiberEquiv (coordColor flip q))
  rw [Nat.card_sigma] at he
  apply Eq.trans _ he.symm
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_fin,overlapCoordinateTotal]

theorem chainCoordinateTotal_le_sixteen (h : recoveredPatternSector ts centered flip p)
    (q : OverlapCoordinate p) : overlapCoordinateTotal p q ≤ 16 := by
  rw [sum_chainTableDegree_eq_total (flip:=flip)]
  exact (Finset.sum_le_sum (fun u _ => chainTableDegree_le_two h q u)).trans_eq (by simp)

private noncomputable def defectSlots (flip : Fin 4 → Bool) (q : OverlapCoordinate p) : ℕ :=
  if (3≤(chainVertexGroups flip (.inl q.1 : ChainVertex p)).card ∧
      3≤(chainVertexGroups flip (.inr q.2 : ChainVertex p)).card) then overlapCoordinateTotal p q else 0

private theorem row_slot_budget (h : recoveredPatternSector ts centered flip p) (s : Quotient p.square) :
    (∑ t : Quotient p.circle, overlapCoordinateTotal p (s,t)) ≤
      4*(chainVertexGroups flip (.inl s : ChainVertex p)).card := by
  let F := fun a : SquareOccurrence (Shapes ts) => Quotient.mk p.square a
  let X := Finset.univ.filter (fun a => F a=s)
  let G := chainVertexGroups flip (.inl s : ChainVertex p)
  have hc : X.card ≤ G.card := by
    apply Finset.card_le_card_of_injOn (f:=fun x => horizontalChainGroup flip x.1)
    · intro a ha
      exact (mem_vertexGroups ..).mpr ⟨a,(Finset.mem_filter.mp ha).2,rfl⟩
    · intro a ha b hb hg
      exact recoveredPatternSector_chain_row h _ _ hg ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have he := sum_overlapCoordinateTotal_square_set p {s}
  simp only [Finset.sum_singleton,Finset.mem_singleton] at he
  apply le_trans _ (b := ∑ x : SquareOccurrence (Shapes ts), if F x=s then ∑ c, (Shapes ts x.1).index x.2 c else 0) ?_
  · apply le_of_eq
    apply Eq.trans _ he
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext; simp
  simp_rw [show ∀ a : SquareOccurrence (Shapes ts),
    (∑ c, (Shapes ts a.1).index a.2 c)=4 from fun a => Cactus.encode_row_sum _ a.2]
  calc
    _ = ∑ _a ∈ X, 4 := (Finset.sum_filter _ _).symm
    _ ≤ 4*G.card := by simp [Nat.mul_comm]; omega

private theorem defect_slot_budget (h : recoveredPatternSector ts centered flip p) :
    (∑ q : OverlapCoordinate p, defectSlots flip q) ≤
      4*exceptionalGroupCount (Quotient.mk p.square) (fun x => horizontalChainGroup flip x.1) := by
  rw [Fintype.sum_prod_type,exceptionalGroupCount,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : 3≤(chainVertexGroups flip (.inl s : ChainVertex p)).card
  · change _ ≤ 4*(if 3≤(chainVertexGroups flip (.inl s : ChainVertex p)).card then _ else 0)
    rw [ite_eq_left hs]
    apply le_trans _ (row_slot_budget h s)
    exact Finset.sum_le_sum fun t _ => by unfold defectSlots; split <;> omega
  · change _ ≤ 4*(if 3≤(chainVertexGroups flip (.inl s : ChainVertex p)).card then _ else 0)
    simp [defectSlots,hs]

/-- All regular-coordinate pairing factors are absorbed exactly by the
factorials of the eight tables. The remaining Wick cost is exponential
only in the exceptional incidence count. -/
theorem chain_contractions_sq_le_factorials (h : recoveredPatternSector ts centered flip p)
    (W : OverlapWickWitness p) :
    (overlapContractionCount p)^2 ≤
      16^(8*exceptionalGroupCount (Quotient.mk p.square) (fun x => horizontalChainGroup flip x.1)) *
        ∏ u, ∏ q : OverlapCoordinate p, (chainTableDegree flip q u).factorial := by
  have localBound (q : OverlapCoordinate p) :
      (overlapCoordinateContractions p q)^2 ≤ 16^(2*defectSlots flip q) *
        ∏ u, (chainTableDegree flip q u).factorial := by
    by_cases he : 3≤(chainVertexGroups flip (.inl q.1 : ChainVertex p)).card ∧
      3≤(chainVertexGroups flip (.inr q.2 : ChainVertex p)).card
    · have hh := (overlapCoordinateContractions_le_pow p q).trans
        (Nat.pow_le_pow_left (chainCoordinateTotal_le_sixteen h q) _)
      have hpow := Nat.pow_le_pow_left hh 2
      have heq : (16^overlapCoordinateTotal p q)^2 = 16^(2*defectSlots flip q) := by
        rw [←pow_mul,defectSlots,ite_eq_left he,Nat.mul_comm (overlapCoordinateTotal p q) 2]
      rw [heq] at hpow
      exact hpow.trans (Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun _ _ => Nat.factorial_pos _)))
    · rw [chain_regular_coordinate_factorial h W q (by omega)]
      simp [defectSlots,he]
  have hh := Finset.prod_le_prod (s:=Finset.univ) fun q _ => localBound q
  rw [Finset.prod_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,←Finset.mul_sum,Finset.prod_comm
    (s:=Finset.univ) (t:=Finset.univ) (f:=fun q u => (chainTableDegree flip q u).factorial)] at hh
  have hc : overlapContractionCount p = ∏ q : OverlapCoordinate p, overlapCoordinateContractions p q := by
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext; simp
  rw [hc]
  apply hh.trans
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have hb := defect_slot_budget h
  omega

/-- Assigning quotient labels injectively gives a table on the original
Gaussian sample-coordinate grid. Unused entries have degree zero. -/
noncomputable def labeledChainTable {d m : ℕ} (flip : Fin 4 → Bool) (u : Fin 4 × Bool)
    (rows : Quotient p.square ↪ Fin m) (cols : Quotient p.circle ↪ Fin d) (z : Fin m × Fin d) : ℕ :=
  ∑ q : OverlapCoordinate p, if (rows q.1,cols q.2)=z then chainTableDegree flip q u else 0

theorem labeledChainTable_factorial_product {d m : ℕ} (flip : Fin 4 → Bool) (u : Fin 4 × Bool)
    (rows : Quotient p.square ↪ Fin m) (cols : Quotient p.circle ↪ Fin d) :
    ∏ z, (labeledChainTable flip u rows cols z).factorial =
      ∏ q : OverlapCoordinate p, (chainTableDegree flip q u).factorial := by
  let e := fun q : OverlapCoordinate p => (rows q.1,cols q.2)
  have ie : Function.Injective e := fun _ _ h => Prod.ext (rows.injective (Prod.ext_iff.mp h).1) (cols.injective (Prod.ext_iff.mp h).2)
  have he (q : OverlapCoordinate p) : labeledChainTable flip u rows cols (e q) = chainTableDegree flip q u := by
    change (∑ a : OverlapCoordinate p, if e a=e q then _ else 0) = _
    simp [ie.eq_iff]
  have hout (z : Fin m × Fin d) (hz : z ∉ Finset.univ.image e) : labeledChainTable flip u rows cols z = 0 := by
    have hh (a : OverlapCoordinate p) : e a ≠ z := fun h => hz (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,h⟩)
    change (∑ a : OverlapCoordinate p, if e a=z then _ else 0) = _
    simp [hh]
  have hsub := Finset.prod_subset (f:=fun z => (labeledChainTable flip u rows cols z).factorial)
    (Finset.subset_univ (Finset.univ.image e)) (fun z _ hz => by rw [hout z hz]; rfl)
  rw [←hsub,Finset.prod_image (fun _ _ _ _ he => ie he)]
  exact Finset.prod_congr rfl (fun q _ => congrArg Nat.factorial (he q))

namespace CorePhysical
open _root_.EllipsoidFitting.Graph.HorizontalJoin HorizontalChainMoments

/-- For any actual global row and column labeling of a surviving fourth term,
the entire Wick multiplicity is dominated by the eight physical table norms
and a constant to a linear power of dimension deficit. -/
theorem collisionFourthTerm_labeled_wick_bound {n d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (h : collisionFourthTerm d m C X ≠ 0)
    (rows : Quotient X.pattern.square ↪ Fin m) (cols : Quotient X.pattern.circle ↪ Fin d) :
    (overlapContractionCount X.pattern : ℝ) ≤ 16^(12*(dimensionDeficit X.trees X.pattern).toNat+36) *
      ∏ u, Real.sqrt (∏ z, ((labeledChainTable (alternatingFlip 2) u rows cols z).factorial:ℝ)) := by
  have he := collisionFourthTerm_exceptional_group_bound hd C X h
  let z := (dimensionDeficit X.trees X.pattern).toNat
  have hz : dimensionDeficit X.trees X.pattern ≤ (z:ℤ) := by dsimp only [z]; omega
  dsimp only [collisionFourthTerm] at h
  split_ifs at h with hs
  · have hN := chain_contractions_sq_le_factorials hs.1 X.witness
    let E := exceptionalGroupCount (Quotient.mk X.pattern.square) (fun x => horizontalChainGroup (alternatingFlip 2) x.1)
    have hpaid : 8*E ≤ 2*(12*z+36) := by
      change 2*(E:ℤ) + _ ≤ _ at he
      omega
    let L (u : Fin 4 × Bool) := ∏ z, (labeledChainTable (alternatingFlip 2) u rows cols z).factorial
    have hL (u) := labeledChainTable_factorial_product (alternatingFlip 2) u rows cols
    have hc : (overlapContractionCount X.pattern)^2 ≤ 16^(2*(12*z+36)) * ∏ u, L u := by
      apply hN.trans
      apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hpaid)
      apply le_of_eq
      exact Finset.prod_congr rfl (fun u _ => (hL u).symm)
    have hcR : (overlapContractionCount X.pattern : ℝ)^2 ≤ (16:ℝ)^(2*(12*z+36)) * ∏ u, (L u:ℝ) := by exact_mod_cast hc
    have hsq : ((16:ℝ)^(12*z+36)* ∏ u, Real.sqrt (L u:ℝ))^2 = (16:ℝ)^(2*(12*z+36))* ∏ u, (L u:ℝ) := by
      rw [mul_pow,←pow_mul,Nat.mul_comm (12*z+36) 2,←Finset.prod_pow]
      simp only [Real.sq_sqrt (Nat.cast_nonneg _)]
    have hpos : 0 ≤ (16:ℝ)^(12*z+36)* ∏ u, Real.sqrt (L u:ℝ) := by positivity
    have hfinal := (sq_le_sq₀ (Nat.cast_nonneg _) hpos).mp (hcR.trans_eq hsq.symm)
    simpa only [L,Nat.cast_prod] using hfinal
  · exact False.elim (h rfl)

end CorePhysical
end EllipsoidFitting.Graph.OriginalEstimatesProof

end
