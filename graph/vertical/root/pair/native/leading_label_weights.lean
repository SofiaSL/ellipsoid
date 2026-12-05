import graph.vertical.root.pair.independent.gap_builder

/-!
# Leading label weights

Exact numerical mass of actual leading words and native gap arrays. The retained root is never counted again. All local normalized weights are the genuine finite rooted Gram weights, including the emp
-/

/-! ## `leading_label_weights` -/

section

/-! Exact numerical mass of actual leading words and native gap arrays.
The retained root is never counted again. All local normalized weights
are the genuine finite rooted Gram weights, including the empty word. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
namespace FreeInterval

theorem leadingWordLabels_normalized_card (d m n : ℕ) (C : GramRootedLeadingWord n) :
    (Nat.card (LeadingWordLabels d m n C) : ℝ)*(d : ℝ)⁻¹^(2*n)=
      gramRootedLeadingWordWeight d m n C:=by
  cases n with
  | zero=>simp [LeadingWordLabels,gramRootedLeadingWordWeight]
  | succ n=>
    change (Nat.card (RootedIntervalLabels C.val.1 C.val.2.val (by omega) d m) : ℝ)*
      (d : ℝ)⁻¹^(2*(n+1))=gramRootedGeneratedColorWeight (gramMinimalConfigurationRaw C.val) (by omega) d m
    rw [rootedIntervalLabels_card C.val.1 C.val.2.val (by omega) C.property]
    rfl

theorem independentLeadingGapLabels_normalized_card (d m r n : ℕ) (C : IndependentLeadingGapArray r n) :
    (Nat.card (IndependentLeadingGapLabels d m r n C) : ℝ)*(d : ℝ)⁻¹^(2*n)=
      gramRestrictedGapArrayWeight d m r n (fun _=>false) C:=by
  induction r generalizing n with
  | zero=>
    cases n with
    | zero=>simp [IndependentLeadingGapLabels,gramRestrictedGapArrayWeight]
    | succ n=>exact Empty.elim C
  | succ r ih=>
    change (Nat.card (LeadingWordLabels d m C.1.val C.2.1 ×
      IndependentLeadingGapLabels d m r (n-C.1.val) C.2.2) : ℝ)*(d : ℝ)⁻¹^(2*n)=_
    rw [Nat.card_prod,Nat.cast_mul]
    have hsplit : 2*n=2*C.1.val+2*(n-C.1.val):=by have h:=C.1.isLt;omega
    rw [hsplit,pow_add]
    calc
      _=((Nat.card (LeadingWordLabels d m C.1.val C.2.1) : ℝ)*(d : ℝ)⁻¹^(2*C.1.val))*
        ((Nat.card (IndependentLeadingGapLabels d m r (n-C.1.val) C.2.2) : ℝ)*
          (d : ℝ)⁻¹^(2*(n-C.1.val))):=by ring
      _=gramRootedLeadingWordWeight d m C.1.val C.2.1*
        gramRestrictedGapArrayWeight d m r (n-C.1.val) (fun _=>false) C.2.2:=by
          exact congrArg₂ (fun a b : ℝ=>a*b)
            (leadingWordLabels_normalized_card d m C.1.val C.2.1) (ih (n-C.1.val) C.2.2)
      _=gramRestrictedGapArrayWeight d m (r+1) n (fun _=>false) C:=
        congrArg (fun a : ℝ=>a*gramRestrictedGapArrayWeight d m r (n-C.1.val) (fun _=>false) C.2.2)
          (gramRestrictedGapWeight_false C.1.val d m C.2.1).symm

theorem independentLeadingGapLabels_normalized_sum (d m r n : ℕ) :
    (∑C : IndependentLeadingGapArray r n,
      (Nat.card (IndependentLeadingGapLabels d m r n C) : ℝ)*(d : ℝ)⁻¹^(2*n))=
        PowerSeries.coeff n ((gramLocalTreeWeightSeries d m)^r):=by
  simp_rw [independentLeadingGapLabels_normalized_card]
  have h:=gramRestrictedGapArrayCoefficient_eq_coeff_product r n d m (fun _=>false)
  simp_rw [gramRestrictedGapWeightSeries_false] at h
  simpa only [gramRestrictedGapArrayCoefficient,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
