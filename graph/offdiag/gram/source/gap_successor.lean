import graph.offdiag.gram.ordered.whole_sample_erasure
import graph.offdiag.gram.ordered.unit_rebuild
import graph.offdiag.gram.original.singleton_mark_transport
import graph.offdiag.gram.intrinsic.tagged_core_ports

/-!
# Gap successor

The actual aligned first unit has the canonical UnitInsert chart
-/

/-! ## `aligned_unit_rebuild` -/

section

/-! # The actual aligned first unit has the canonical UnitInsert chart

The complete leading interval and fresh orientation are derived from the
same original matching. The predecessor is determined by the literal
positive starting position. Empty decoration and positive decoration
share one actual reconstruction statement.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- A whole original offcore sample unit reconstructs through UnitInsert
at its determined predecessor, without supplying a local word, an old
minimum, a fresh orientation, or a desired reconstruction as a premise. -/
theorem exists_gramSourceAlignedUnit_rebuild {k : ℕ}
    (A : GramMinimalConfiguration k) (hk : 0 < k) (a : Fin k) (ha : 0 < a.val)
    (B : GramIntrinsicCleanBlocks A.1)
    (hBS : (gramIntrinsicDamagedGraph A.1).Adj
      (.inr (.inl B)) (.inl (Quotient.mk A.1.sample a)))
    (hB : GramIntrinsicBridgeCore A.1 (.inr (.inl B)))
    (hS : ¬GramIntrinsicBridgeCore A.1 (.inl (Quotient.mk A.1.sample a)))
    (I : GramWholeOffcoreSampleInterval A.1 hk a (.inl B))
    (hstart : I.start=a) (hwrap : a.val+I.length < k) :
    ∃ q : ℕ,∃ hq : 0 < q,∃ hlen : q+(I.length+1)=k,∃ j : Fin q,
      j.val+1=a.val ∧ ∃ C : GramCompleteOffcoreUnit (I.length+1),
        ∃ Q : GramMinimalConfiguration q,
          gramMinimalConfigurationLengthEquiv hlen
            (gramOrderedUnitInsert hq j (I.length+1) C Q)=A := by
  by_cases hz : I.length=0
  · rcases I with ⟨n,hnlt,b,hedges,hroot,hcl⟩
    change n=0 at hz
    subst n
    let J : GramWholeOffcoreSampleInterval A.1 hk a (.inl B) :=
      ⟨0,hnlt,b,hedges,hroot,hcl⟩
    obtain ⟨q,hq,hlen,j,hj,π,Q,hrec⟩ := gramOrderedWholeSample_empty_unit_record
      A hk a ha B hBS hB hS J rfl hstart
    refine ⟨q,hq,hlen,j,hj,(π,()),Q,?_⟩
    exact (gramOrderedUnitInsert_empty_operation hq hlen j π Q).trans hrec
  have hn0 : 0 < I.length := by omega
  let i : Fin (k-I.length) := ⟨a.val,by omega⟩
  have hi : 0 < i.val := ha
  have halign : I.start=gramOrderedLeadingStart hk (Nat.le_of_lt I.length_lt) hn0
      (Nat.sub_pos_of_lt I.length_lt) i := by
    rw [hstart]
    apply Fin.ext
    change a.val=if a.val=0 then k-I.length else a.val
    rw [ite_eq_right (by omega : ¬a.val=0)]
  obtain ⟨q,hq,hlen,j,hj,π,Q,hE,hrec⟩ := gramOrderedWholeSample_unit_record
    A hk a B hBS hB hS I hn0 i halign hi
  let P := gramOrderedWholeSampleLeadingWord A hk a B hBS hB hS I hn0
  refine ⟨q,hq,by omega,j,hj,(π,gramRootedLeadingWordOfSlice hn0 P),Q,?_⟩
  have he := gramOrderedUnitInsert_two_operations hk (Nat.le_of_lt I.length_lt)
    hn0 hq hlen i j hj π P Q
  exact he.trans hrec

end EllipsoidFitting.Graph.CompressedLiftGram

end
