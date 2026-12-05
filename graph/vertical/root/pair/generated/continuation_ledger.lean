import graph.vertical.root.pair.gram.normal_trace_circles
import Mathlib.Data.Fintype.EquivFin
import graph.finite.quotient.boundary_merge

/-!
# Continuation ledger

This module collects the following parts, each in its own section:

- `class_mass`: The genuine generated minimum has its exact signed dimension power
- `continuation_ledger`: The exact joint row/circle ledger of the genuine mixed word
-/

/-! ## `class_mass` -/

section

/-! # The genuine generated minimum has its exact signed dimension power

The same original matching admits at most all functions on its generated
row and circle classes. Free numerical coincidences are included. Gaussian
normalization then yields the exact aspect factor and signed deficit power;
no positivity or compulsory loss bound for that deficit is imposed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]

theorem normalizedGeneratedColorWeight_aspect (E R C d m : ℕ) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (m : ℝ)^R*(d : ℝ)^C*(d : ℝ)⁻¹^(2*E)=
      (γ/2)^R*(d : ℝ)^(1-(2*(E : ℤ)+1-(2*(R : ℤ)+(C : ℤ)))):=by
  have hd0:(d : ℝ)≠0:=by exact_mod_cast hd.ne'
  have hm:(m : ℝ)=(γ/2)*(d : ℝ)^2:=by
    have hh:(m : ℝ)/(d : ℝ)^2=γ/2:=by linarith
    exact ((div_eq_iff (pow_ne_zero 2 hd0)).mp hh).trans (by ring)
  have hp:(d : ℝ)^(2*R)*(d : ℝ)^C*(d : ℝ)⁻¹^(2*E)=
      (d : ℝ)^(1-(2*(E : ℤ)+1-(2*(R : ℤ)+(C : ℤ)))):=by
    calc
      _=(d : ℝ)^((2*R : ℕ) : ℤ)*(d : ℝ)^(C : ℤ)*(d : ℝ)^(-((2*E : ℕ) : ℤ)):=by
        simp only [zpow_natCast,zpow_neg,inv_pow]
      _=(d : ℝ)^(((2*R : ℕ) : ℤ)+(C : ℤ)-((2*E : ℕ) : ℤ)):=by
        rw [←zpow_add₀ hd0,←zpow_add₀ hd0]
        congr 1
      _=_:=by congr 1;push_cast;ring
  rw [hm,mul_pow,←pow_mul]
  calc
    _=(γ/2)^R*((d : ℝ)^(2*R)*(d : ℝ)^C*(d : ℝ)⁻¹^(2*E)):=by ring
    _=_:=by rw [hp]

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `continuation_ledger` -/

section

/-! # The exact joint row/circle ledger of the genuine mixed word

All original source sizes and all auxiliary Gram lengths cancel from the
identity. What remains is the true continuation cost and the true singleton
classes of the SAME original mate-generated physical kernels.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type*} [Fintype B]

theorem properHorizontalShape_balanced {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    τ.Balanced:=by
  obtain ⟨j,hj,ts,_,rfl⟩:=hτ
  have hne : (List.ofFn (fun i=>Cactus.encode (ts i)))≠[]:=by
    intro h
    have hh:=congrArg List.length h
    simp only [List.length_ofFn,List.length_nil] at hh
    omega
  apply FramedShape.chain_balanced hne
  intro σ hσ
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hσ
  exact Cactus.encode_balanced (ts i)

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
