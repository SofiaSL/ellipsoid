import graph.offdiag.schur.projected_deficit_decomposition
import Mathlib.LinearAlgebra.Matrix.ToLin
import graph.offdiag.graph_terminal_decay
import graph.horizontal.source
import model.basic
import graph.construction_parameters
import graph.offdiag.lift

/-!
# Tracefree lift energy

This module collects the following parts, each in its own section:

- `nonroot_polynomial_surrogate`
- `tracefree_lift_energy`: Exact energy of the genuine trace-free inverse lift
-/

/-! ## `nonroot_polynomial_surrogate` -/

section

open Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.NonrootSourceSurrogate
open GramRankOne MPInverse
variable {d m : ℕ}

/-- The literal scalar projected-identity channel, with its true d divisor. -/
noncomputable def sourceScalar (v : Fin m → Fin d → ℝ) : (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun w := (sampleNormVector v ⬝ᵥ w)/(d : ℝ)
  map_add' x y := by simp only [dotProduct_add,add_div]
  map_smul' a x := by simp only [dotProduct_smul,smul_eq_mul,mul_div_assoc,RingHom.id_apply]

@[simp] theorem sourceScalar_apply (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    sourceScalar v w=(sampleNormVector v ⬝ᵥ w)/(d : ℝ) := rfl

end EllipsoidFitting.Graph.CompressedLiftGram.NonrootSourceSurrogate

end
