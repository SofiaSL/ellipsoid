import graph.multi.walk.source_model
import graph.multi.walk.selected.general
import graph.offdiag.schur.stationary.source
import graph.stationary.open_clean_row_fibers

/-!
# One walk

The selection of one walk `b` of a multi-walk source: the instance of `Selection` for the
decomposition `walkSplit b` of the walks into `b` and the others, with the one-walk stationary
model identified with the multi-walk model over `Unit`.

- `one_walk_chart`: the factor and slot charts. Every original source factor and every factor of
  an unselected walk is retained with its full degree.
- `one_walk_rows`: the row chart. All source attachments and all other walks' rows are retained,
  and the generated row relations correspond.
-/

/-! ## `one_walk_chart` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {F I : Type}

abbrev RetainedFactor (l : I→ℕ) (b : I):=MultiWalkSource.Factor F I (setLength l b 0)
noncomputable def retainedDegree (r : F→ℕ) (l : I→ℕ) (b : I) :
    RetainedFactor (F:=F) l b→ℕ:=MultiWalkSource.degree r (setLength l b 0)

/-- The walk `b` and the other walks. -/
noncomputable def walkSplit (b : I) : {c : I // c≠b} ⊕ Unit ≃ I where
  toFun
    | .inl c=>c.val
    | .inr _=>b
  invFun c:=if h : c=b then .inr () else .inl ⟨c,h⟩
  left_inv:=by
    rintro (⟨c,h⟩|⟨⟩)
    · simp [h]
    · simp
  right_inv c:=by by_cases h : c=b <;> simp [h]

theorem walkLengths (l : I→ℕ) (b : I) (n : ℕ) :
    Selection.Lengths (walkSplit b) (setLength l b n) (setLength l b 0) (fun _=>n)
      (fun c=>l c.val) :=
  ⟨fun _=>setLength_same l b n,fun _=>setLength_same l b 0,
    fun c=>by simp [walkSplit,setLength_other _ _ _ _ c.property],
    fun c=>by simp [walkSplit,setLength_other _ _ _ _ c.property]⟩

/-- The one-walk stationary model is the multi-walk model over `Unit`. -/
def unitFactorEquiv (G : Type) (n : ℕ) :
    StationaryGramSource.Factor G n≃MultiWalkSource.Factor G Unit (fun _=>n) :=
  Equiv.sumCongr (Equiv.refl G) (Equiv.uniqueSigma (fun _ : Unit=>Fin n × Fin 4)).symm

noncomputable def factorEquiv (l : I→ℕ) (b : I) (n : ℕ) :
    StationaryGramSource.Factor (RetainedFactor (F:=F) l b) n≃
      MultiWalkSource.Factor F I (setLength l b n):=
  (unitFactorEquiv _ n).trans (Selection.factorEquiv (walkLengths l b n))

noncomputable def factorForward (l : I→ℕ) (b : I) (n : ℕ) :
    StationaryGramSource.Factor (RetainedFactor (F:=F) l b) n→
      MultiWalkSource.Factor F I (setLength l b n) := factorEquiv l b n

/-- A factor of another walk keeps its walk and its position. -/
theorem factorForward_other (l : I→ℕ) (b : I) (n : ℕ) {c : I} (e : Fin (setLength l b 0 c))
    (u : Fin 4) : factorForward (F:=F) l b n (.inl (.inr ⟨c,(e,u)⟩))=
      .inr ⟨c,(⟨e.val,(walkLengths l b n).lt_of_retained e.isLt⟩,u)⟩ := rfl

theorem factorEquiv_degree (r : F→ℕ) (l : I→ℕ) (b : I) (n : ℕ)
    (x : StationaryGramSource.Factor (RetainedFactor (F:=F) l b) n) :
    MultiWalkSource.degree r (setLength l b n) (factorEquiv l b n x)=
      StationaryGramSource.degree (retainedDegree r l b) n x:=by
  rcases x with (x|x)|x <;> rfl

noncomputable def slotEquiv (r : F→ℕ) (l : I→ℕ) (b : I) (n : ℕ) :
    GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) n)≃
      GlobalSlots (MultiWalkSource.degree r (setLength l b n)):=
  OriginalColorChart.slotEquiv _ _ (factorEquiv l b n) (factorEquiv_degree r l b n)

theorem slotEquiv_factor (r : F→ℕ) (l : I→ℕ) (b : I) (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) n)) :
    (slotEquiv r l b n z).1=factorEquiv l b n z.1:=rfl

@[simp] theorem slotEquiv_source (r : F→ℕ) (l : I→ℕ) (b : I) (n : ℕ)
    (f : F) (u : Fin (r f)) : slotEquiv r l b n ⟨.inl (.inl f),u⟩=⟨.inl f,u⟩:=rfl

noncomputable def rawPairingEquiv (r : F→ℕ) (l : I→ℕ) (b : I) (n : ℕ) :
    StationaryGramSource.RawPairing (retainedDegree r l b) n≃
      MultiWalkSource.RawPairing r (setLength l b n):=
  OriginalColorChart.rawPairingEquiv _ _ (factorEquiv l b n) (factorEquiv_degree r l b n)

theorem rawPairingEquiv_mate (r : F→ℕ) (l : I→ℕ) (b : I) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) n)) :
    (rawPairingEquiv r l b n P).val (slotEquiv r l b n z)=slotEquiv r l b n (P.val z):=
  OriginalColorChart.rawPairingEquiv_mate _ _ (factorEquiv l b n) (factorEquiv_degree r l b n) P z
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `one_walk_rows` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {F R I : Type}

abbrev RetainedRow (l : I→ℕ) (b : I) := R ⊕ EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary.OtherWalkRows l b

/-- One-walk stationary rows are the multi-walk rows over `Unit`. -/
def unitRowEquiv (S : Type) (n : ℕ) :
    StationaryGramSource.PhysicalRow S n≃MultiWalkSource.Row S Unit (fun _=>n) :=
  Equiv.sumCongr (Equiv.refl S) (Equiv.uniqueSigma (fun _ : Unit=>Fin (n+1))).symm

noncomputable def rowEquiv (l : I→ℕ) (b : I) (n : ℕ) :
    StationaryGramSource.PhysicalRow (RetainedRow (R:=R) l b) n≃MultiWalkSource.Row R I (setLength l b n) :=
  (unitRowEquiv _ n).trans (Selection.rowEquiv (walkLengths l b n))

noncomputable def retainedAttachment (α : F→ Attachment R I) (l : I→ℕ) (b : I) :
    RetainedFactor (F:=F) l b→ RetainedRow (R:=R) l b⊕Fin 2 :=
  fun x=>Sum.map id Prod.snd (Selection.retainedAttachment (walkSplit b).symm
    (walkLengths l b 0).zero_of (walkLengths l b 0).row_of α x)

theorem unit_factorRow {G S : Type} (a : G→ Attachment S Unit) (n : ℕ)
    (z : StationaryGramSource.Factor G n) :
    unitRowEquiv S n (StationaryGramSource.factorRow (fun x=>Sum.map id Prod.snd (a x)) n z)=
      MultiWalkSource.factorRow a (fun _=>n) (unitFactorEquiv G n z) := by
  rcases z with g|⟨e,u⟩
  · rcases ha : a g with q|⟨⟨⟩,t⟩ <;>
      simp [StationaryGramSource.factorRow,MultiWalkSource.factorRow,ha,attachRow,unitRowEquiv,
        unitFactorEquiv,StationaryGramSource.endpoint]
  · rfl

theorem factorRow_chart (α : F→ Attachment R I) (l : I→ℕ) (b : I) (n : ℕ)
    (z : StationaryGramSource.Factor (RetainedFactor (F:=F) l b) n) :
    rowEquiv (R:=R) l b n (StationaryGramSource.factorRow (retainedAttachment α l b) n z)=
      MultiWalkSource.factorRow α (setLength l b n) (factorEquiv l b n z):=by
  change Selection.rowEquiv (walkLengths l b n) (unitRowEquiv _ n
    (StationaryGramSource.factorRow (fun x=>Sum.map id Prod.snd (Selection.retainedAttachment
      (walkSplit b).symm (walkLengths l b 0).zero_of (walkLengths l b 0).row_of α x)) n z))=_
  rw [unit_factorRow]
  exact Selection.factorRow_chart (walkLengths l b n) α _

theorem slotRow_chart (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I) (n : ℕ)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) n)) :
    rowEquiv (R:=R) l b n (StationaryGramSource.factorRow (retainedAttachment α l b) n z.1)=
      MultiWalkSource.factorRow α (setLength l b n) (slotEquiv r l b n z).1:=by
  rw [slotEquiv_factor,factorRow_chart]

section Chart
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I) (n : ℕ)
  (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)

theorem rowSetoid_chart_iff
    (x y : StationaryGramSource.PhysicalRow (RetainedRow (R:=R) l b) n) :
    (StationaryGramSource.rowSetoid (retainedDegree r l b) (retainedAttachment α l b) n P).r x y↔
      (MultiWalkSource.rowSetoid r α (setLength l b n) (rawPairingEquiv r l b n P)).r
        (rowEquiv (R:=R) l b n x) (rowEquiv (R:=R) l b n y):=
  MateSetoid.rel_iff_of_chart (slotEquiv r l b n) (rowEquiv (R:=R) l b n)
    (fun z=>(slotRow_chart r α l b n z).symm) (rawPairingEquiv_mate r l b n P) x y

noncomputable def rowQuotientChartEquiv :
    Quotient (StationaryGramSource.rowSetoid (retainedDegree r l b) (retainedAttachment α l b) n P)≃
      Quotient (MultiWalkSource.rowSetoid r α (setLength l b n) (rawPairingEquiv r l b n P)):=
  Quotient.congr (rowEquiv (R:=R) l b n) (rowSetoid_chart_iff r α l b n P)
end Chart
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end
