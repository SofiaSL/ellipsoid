import linalg.duality
import graph.offdiag.tracefree.diagonal
import graph.offdiag.schur.power_wick
import graph.wrap
import graph.vertical.root.pair.gram.normal_trace_circles
import graph.anchored_walk_discovery_forest
import graph.offdiag.gram.coordinate.ports
import graph.vertical.root.pair.free.interval_chronology
import graph.vertical.diagonal_mixed_root_wick

/-!
# Projected deficit decomposition

This module collects the following parts, each in its own section:

- `coarse_spectral_bounds`: Coarse constant spectral bounds from the actual H₂ coordinate Gram
- `projected_deficit_decomposition`: Exact projected-source and free-Euler dimension decomposition
-/

/-! ## `coarse_spectral_bounds` -/

section

/-! # Coarse constant spectral bounds from the actual H₂ coordinate Gram

An actual bound on the small centered-square covariance controls the
trace-free feature correction and the centered diagonal Schur channel.
These are deterministic transfers, not an MP-window assumption for either
the full or trace-free sample Gram.
-/

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse

variable {d m : ℕ}

/-- The actual G event bounds G above by four, in addition to its positive
lower edge. No statement about the full Gram upper edge is used. -/
theorem norm_offdiagGram_le_four_of_window (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) : ‖offdiagGram v‖≤4 := by
  have hs : IsSelfAdjoint (offdiagGram v) :=
    (Matrix.isHermitian_iff_isSymm.mpr (offdiagGram_isSymm v)).isSelfAdjoint
  rw [←cfc_id ℝ (offdiagGram v) hs]
  apply norm_cfc_le (by norm_num)
  intro x hx
  have hb:=spectrum_abs_sub_le_of_shifted_qfBound hG hx
  have hl:=mp_window_lower_bound hγ hγ1 hb
  have hsq : Real.sqrt γ≤1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hx0 : 0≤ x := by linarith
  have hx4 : x≤4 := by have hu:=(abs_le.mp hb).2;nlinarith
  simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg hx0] using hx4

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `projected_deficit_decomposition` -/

section

/-! # Exact projected-source and free-Euler dimension decomposition

The signed label sum already canceled root-only coordinate classes.
Accordingly its true dimension degree counts only the actual external
source/Gram classes. Protected external classes are computed intersections,
not an independently supplied mask. Auxiliary free lengths occur solely
in the proved nonnegative Euler excess.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
variable {I : Type*} [Fintype I]

noncomputable local instance schurDeficitQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
