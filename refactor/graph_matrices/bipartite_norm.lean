import refactor.graph_matrices.parity

/-!
# The separator norm bound for the `d × d` graph matrices of the proof

* `opNorm_submatrix_le`: a submatrix along injective row and column maps has smaller operator norm.
* `opNorm_bipartite_le`: the `d × d` matrix of a `BipartiteShape` (`graph/cactus.lean`) is a
  submatrix of the library matrix of `ofBipartite`, so its norm is at most that norm.
* `measure_opNorm_ge_le_bipartite`: the separator norm bound for `BipartiteShape.matrix`.
-/

open MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.GraphMatrix

open EllipsoidFitting.Graph

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [DecidableEq ι]
  [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']

/-- Extending a function by zero along an injective map preserves sums against it. -/
theorem sum_extend_by_zero {g : κ' → κ} (hg : Function.Injective g) (x : κ' → ℝ) (F : κ → ℝ → ℝ)
    (hF : ∀ k, F k 0 = 0) :
    (∑ k, F k (Function.extend g x 0 k)) = ∑ j, F (g j) (x j) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) fun k _ hk => ?_,
    Finset.sum_image fun a _ b _ h => hg h]
  · exact Finset.sum_congr rfl fun j _ => by rw [hg.extend_apply]
  · have : ¬∃ j, g j = k := fun ⟨j, hj⟩ => hk (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    rw [Function.extend_apply' _ _ _ this, Pi.zero_apply, hF]

/-- **Submatrices have smaller norm.** -/
theorem opNorm_submatrix_le (A : Matrix ι κ ℝ) {f : ι' → ι} {g : κ' → κ}
    (hf : Function.Injective f) (hg : Function.Injective g) : ‖A.submatrix f g‖ ≤ ‖A‖ := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let y : EuclideanSpace ℝ κ := WithLp.toLp 2 (Function.extend g (WithLp.ofLp x) 0)
  have hy : ‖y‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact sum_extend_by_zero hg (WithLp.ofLp x) (fun _ t => ‖t‖ ^ 2) (fun _ => by simp)
  have hmul : ∀ i, (A *ᵥ WithLp.ofLp y) (f i) = (A.submatrix f g *ᵥ WithLp.ofLp x) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, y]
    exact sum_extend_by_zero hg (WithLp.ofLp x) (fun k t => A (f i) k * t) (fun _ => mul_zero _)
  have hA := Matrix.l2_opNorm_mulVec A y
  rw [hy] at hA
  refine le_trans ?_ hA
  change ‖(EuclideanSpace.equiv ι' ℝ).symm (A.submatrix f g *ᵥ WithLp.ofLp x)‖ ≤
    ‖(EuclideanSpace.equiv ι ℝ).symm (A *ᵥ WithLp.ofLp y)‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖(A.submatrix f g *ᵥ WithLp.ofLp x) i‖ ^ 2 =
      ∑ i, ‖(A *ᵥ WithLp.ofLp y) (f i)‖ ^ 2 := by simp only [hmul]
    _ = ∑ i' ∈ Finset.univ.image f, ‖(A *ᵥ WithLp.ofLp y) i'‖ ^ 2 :=
        (Finset.sum_image (s := Finset.univ) (f := fun i' => ‖(A *ᵥ WithLp.ofLp y) i'‖ ^ 2)
          fun a _ b _ h => hf h).symm
    _ ≤ ∑ i', ‖(A *ᵥ WithLp.ofLp y) i'‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

/-- The `d × d` matrix of a bipartite shape is a submatrix of the library matrix. -/
theorem opNorm_bipartite_le (τ : BipartiteShape) {m d : ℕ} (v : Fin m → Fin d → ℝ) :
    ‖τ.matrix v‖ ≤ ‖(ofBipartite τ).matrix v‖ := by
  have hsub : τ.matrix v = ((ofBipartite τ).matrix v).submatrix
      (fun i : Fin d => fun _ : Unit => (Sum.inr i : Label m d))
      (fun j : Fin d => fun _ : Unit => (Sum.inr j : Label m d)) := by
    ext i j
    exact (ofBipartite_matrix τ v i j).symm
  have hinj : Function.Injective (fun i : Fin d => fun _ : Unit => (Sum.inr i : Label m d)) :=
    fun i j h => Sum.inr_injective (congrFun h ())
  rw [hsub]
  exact opNorm_submatrix_le _ hinj hinj

/-- **The separator norm bound for bipartite shapes.** For a `BipartiteShape` with
`τ.squares ≤ m`, `τ.circles ≤ d`, and any `w₀ ≥ 1` below the weight of every vertex separator of
`ofBipartite τ`, the `d × d` graph matrix satisfies
`P(‖M_τ‖ ≥ t) ≤ separatorMomentBound / t^{2q}`, `q = 2^j`. -/
theorem measure_opNorm_ge_le_bipartite (τ : BipartiteShape) {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hS : τ.squares ≤ m) (hC : τ.circles ≤ d) {w0 : ℕ} (hw0pos : 1 ≤ w0)
    (hw0 : ∀ X, (ofBipartite τ).IsSeparator X → w0 ≤ ∏ v ∈ X, (ofBipartite τ).vertexWeight m d v)
    (j : ℕ) {t : ℝ} (ht : 0 < t) :
    gaussianSample d m {v | t ≤ ‖τ.matrix v‖} ≤
      ENNReal.ofReal ((ofBipartite τ).separatorMomentBound m d (2 ^ j) w0 / t ^ (2 * 2 ^ j)) := by
  refine (measure_mono (show {v | t ≤ ‖τ.matrix v‖} ⊆ {v | t ≤ ‖(ofBipartite τ).matrix v‖} from
    fun v hv => le_trans hv (opNorm_bipartite_le τ v))).trans ?_
  exact (ofBipartite τ).measure_opNorm_ge_le_separator hm hd (by simpa using hS) (by simpa using hC)
    (isProper_ofBipartite τ d) hw0pos hw0 j ht

end EllipsoidFitting.GraphMatrix
