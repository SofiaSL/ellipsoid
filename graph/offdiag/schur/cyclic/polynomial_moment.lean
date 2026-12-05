import graph.offdiag.schur.power_wick
import graph.vertical.diagonal_mixed_root_wick
import graph.offdiag.schur.polynomial.replacement

/-!
# Polynomial moment

This module collects the following parts, each in its own section:

- `power_wick`: Exact cyclic products of Schur power blocks. All endpoint H₂ factors are literal original factors of one global Wick pairing. Sample paths may repeat, and the trace-free coordinate projectors keep the
- `polynomial_moment`: Finite signed polynomial moments of the actual centered Schur kernel. The full cyclic Wick pairing stays coupled while every Gram-power length and every polynomial coefficient is summed. The scalar di
-/

/-! ## `power_wick` -/

section

/-! Exact cyclic products of Schur power blocks. All endpoint H₂ factors
are literal original factors of one global Wick pairing. Sample paths may
repeat, and the trace-free coordinate projectors keep their signs. -/
open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite
variable {j d m : ℕ}

abbrev SchurCyclicGramFactor (l : Fin j → ℕ) := Σb : Fin j,GramTraceFactor (l b)
abbrev SchurCyclicRoot (j : ℕ) := Fin j × Fin 2
abbrev SchurCyclicSamples (l : Fin j → ℕ) (m : ℕ) := ∀b,Fin (l b+1) → Fin m
abbrev SchurCyclicCoordinates (l : Fin j → ℕ) (d : ℕ) := ∀b,Fin (l b) → Fin d × Fin d

def SchurCyclicCoordinateValid {l : Fin j → ℕ} (D : SchurCyclicCoordinates l d) : Prop :=
  ∀b e,(D b e).1≠(D b e).2

def schurCyclicCoordinate {l : Fin j → ℕ} (A : SchurCyclicSamples l m)
    (D : SchurCyclicCoordinates l d) (f : SchurCyclicGramFactor l) : Fin m × Fin d :=
  gramTraceCoordinate (VerticalRootPairGramWick.pathLabels (A f.1) (D f.1)) f.2

def schurCyclicRootSample {l : Fin j → ℕ} (A : SchurCyclicSamples l m)
    (b : SchurCyclicRoot j) : Fin m := schurPathRootSamples (A b.1) b.2

def schurCyclicRootOutput (e : TraceEndpoints j d) (b : SchurCyclicRoot j) : Fin d :=
  ![(e b.1).1,(e b.1).2] b.2

noncomputable def schurCyclicPowerBlock (v : Fin m → Fin d → ℝ) (n : ℕ) : Mat d :=
  (traceFreeDiagonalCoordinates v)ᵀ*(offdiagGram v)^n*traceFreeDiagonalCoordinates v

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `polynomial_moment` -/

section

/-! Finite signed polynomial moments of the actual centered Schur kernel.
The full cyclic Wick pairing stays coupled while every Gram-power length
and every polynomial coefficient is summed. The scalar direction is removed
by its exact one-dimensional trace, including the genuine constant term. -/
open Matrix MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite OriginalEstimatesProof
variable {j d m : ℕ}

theorem traceFreeDiagonalSchurPolynomialKernel_eq_sum_powerBlocks
    (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    traceFreeDiagonalSchurPolynomialKernel v p=
      ∑n : Fin (p.natDegree+1),p.coeff n.val • schurCyclicPowerBlock v n.val := by
  unfold traceFreeDiagonalSchurPolynomialKernel
  simp only [Polynomial.aeval_eq_sum_range,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  exact (Fin.sum_univ_eq_sum_range (fun n : ℕ=>p.coeff n • schurCyclicPowerBlock v n)
    (p.natDegree+1)).symm

end EllipsoidFitting.Graph.CompressedLiftGram

end
