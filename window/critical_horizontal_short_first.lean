import graph.polynomial.spectral_escape
import graph.polynomial.vertical.schur_grid_projection
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import graph.polynomial.collision.critical_fourth
import model.invariance
import graph.coefficient_bounds

/-!
# Critical horizontal short first

This module collects the following parts, each in its own section:

- `critical_escape_sum`: Spectral escape from the sum of collision norms
- `critical_horizontal_short_moments`: High operator moments for horizontal collisions with bounded word cost
-/

/-! ## `critical_escape_sum` -/

section

/-! # Spectral escape from the sum of collision norms

Outside the enlarged spectral edge, all earlier Chebyshev kernels are bounded
by the terminal kernel. Normalization by that kernel permits a single total
collision budget of one half along the full escape chain.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window
open EllipsoidFitting.Graph Graph.ProperRecursion Quantitative Graph.OriginalEstimatesProof

private theorem unit_kernel_recurrence (lam : ℝ) (n : ℕ) :
    lam*(varianceChebyshev 1 (n+1)).eval lam =
      (varianceChebyshev 1 (n+2)).eval lam + (varianceChebyshev 1 n).eval lam := by
  rw [varianceChebyshev_add_two]
  simp

/-- Outside the edge the modulus of every Chebyshev mode grows geometrically.
When the degree is at least two and `b ≤ 1/4`, the growth has prefactor two. -/
theorem escape_kernel_growth {lam b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4)
    (hLam : 2+b^2 ≤ |lam|) :
    let U := fun n => |(varianceChebyshev 1 n).eval lam|
    Monotone U ∧ ∀ J : ℕ, 2 ≤ J → 2*(1+b)^J ≤ U J := by
  let U := fun n => |(varianceChebyshev 1 n).eval lam|
  have hU (n : ℕ) : 0 ≤ U n := abs_nonneg _
  have hroom : 1/(1+b)+(1+b) ≤ |lam| := by
    have he : 1/(1+b)+(1+b)=2+b^2/(1+b) := by field_simp; ring
    rw [he]
    exact (add_le_add_right (div_le_self (sq_nonneg _) (by linarith : 1≤1+b)) 2).trans hLam
  have hs (n : ℕ) : (1+b)*U n ≤ U (n+1) := by
    induction n with
    | zero =>
      simp only [U,varianceChebyshev_zero,eval_one,abs_one,mul_one,zero_add,varianceChebyshev_one,eval_X]
      linarith only [hLam,hb',sq_nonneg b]
    | succ n ih =>
      have hprev : U n ≤ 1/(1+b)*U (n+1) := by
        rw [one_div, inv_mul_eq_div]
        exact (le_div_iff₀ (by linarith)).mpr ((mul_comm _ _).le.trans ih)
      have hrec := abs_add_le ((varianceChebyshev 1 (n+2)).eval lam) ((varianceChebyshev 1 n).eval lam)
      rw [←unit_kernel_recurrence,abs_mul] at hrec
      change |lam| *U (n+1) ≤ U (n+2)+U n at hrec
      linarith only [hrec,hprev,mul_le_mul_of_nonneg_right hroom (hU (n+1))]
  refine ⟨monotone_nat_of_le_succ (fun n => (le_mul_of_one_le_left (hU n) (by linarith : 1≤1+b)).trans (hs n)),?_⟩
  intro J hJ
  induction J, hJ using Nat.le_induction with
  | base =>
    have he : U 2 = |lam^2-1| := by
      dsimp [U]
      rw [show (2:ℕ)=0+2 by decide,varianceChebyshev_add_two]
      simp [sq]
    change 2*(1+b)^2 ≤ U 2
    rw [he]
    apply le_trans _ (le_abs_self _)
    have hsq := pow_le_pow_left₀ (show 0≤2+b^2 by positivity) hLam 2
    rw [sq_abs] at hsq
    nlinarith only [hsq,sq_nonneg (b^2),sq_nonneg b,hb']
  | succ n hn ih =>
    rw [pow_succ]
    exact (by nlinarith only [mul_le_mul_of_nonneg_right ih (show 0≤1+b by linarith),hs n] :
      2*((1+b)^n*(1+b)) ≤ U (n+1))

/-- A scalar recurrence with total forcing at most one half still detects
every eigenvalue outside the spectral edge at the original terminal threshold. -/
private theorem scalar_escape_sum {J : ℕ} {lam b : ℝ} (hb : 0< b) (hb' : b≤1/4)
    (hLam : 2+b^2 ≤ |lam|) (hJ : 2≤ J) (z e : ℕ → ℝ) (hz : z 0=1) (ho : z 1=lam)
    (hrec : ∀ n, lam*z (n+1)=z (n+2)+z n+e (n+1))
    (he : ∑ s ∈ Finset.Ico 1 J, |e s| ≤ 1/2) :
    (1+b)^J ≤ |z J| := by
  let U := fun n => (varianceChebyshev 1 n).eval lam
  have hsol := three_term_propagation lam z e (varianceChebyshev 1) (by simp) (by simp)
    (fun n => by simp [varianceChebyshev_add_two]) hz ho hrec J
  simp only [aeval_def] at hsol
  change z J = U J - ∑ s ∈ Finset.Ico 1 J, U (J-1-s)*e s at hsol
  obtain ⟨hmono,hlarge⟩ := escape_kernel_growth hb hb' hLam
  have herr : |∑ s ∈ Finset.Ico 1 J, U (J-1-s)*e s| ≤ |U J| *(1/2) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ s ∈ Finset.Ico 1 J, |U J| * |e s| := Finset.sum_le_sum (fun s _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hmono (show J-1-s ≤ J by omega)) (abs_nonneg _))
      _ = |U J| *(∑ s ∈ Finset.Ico 1 J, |e s|) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have h := abs_add_le (z J) (∑ s ∈ Finset.Ico 1 J, U (J-1-s)*e s)
  rw [(eq_sub_iff_add_eq.mp hsol)] at h
  linarith only [h,herr,hlarge J hJ]

/-- Controlling the total collision norm and one terminal horizontal level
confines the retained spectrum. No bound is imposed on an individual location. -/
theorem retained_edge_of_collision_sum {d m J : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) {τ b : ℝ} (hb : 0< b) (hb' : b≤1/4) (hroom : b^2≤τ)
    (hJ : 2≤ J) (hc : ∑ s ∈ Finset.Ico 1 J, ‖semicircleCollision f s v‖ ≤ 1/2)
    (hterminal : ‖horizontalRecurrenceLevel f J v‖ < (1+b)^J) :
    QFBound (evaluate v f) (2+τ) := by
  let Q := evaluate v f
  let H := fun s => horizontalRecurrenceLevel f s v
  have hsym := evaluate_isSymm f v
  have hHerm : Q.IsHermitian := isHermitian_iff_isSymm.mpr hsym
  have hev (i : Fin d) : |hHerm.eigenvalues i| ≤ 2+τ := by
    by_contra! hbad
    let lam := hHerm.eigenvalues i
    let w := hHerm.eigenvectorBasis i
    let x : Fin d → ℝ := w
    have hx : x ⬝ᵥ x = 1 := by
      have h := real_inner_self_eq_norm_sq w
      rw [hHerm.eigenvectorBasis.orthonormal.1 i, one_pow] at h
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using h
    have heig : Q *ᵥ x = lam • x := hHerm.mulVec_eigenvectorBasis i
    let F := fun (A : Mat d) => x ⬝ᵥ (A *ᵥ x)
    have hbound (A : Mat d) : |F A| ≤ ‖A‖ := by
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) x (A *ᵥ x)
      have hp := CompressedLiftGram.dotProduct_mulVec_self_le_l2_opNorm A x
      change (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ ‖A‖^2 * (x ⬝ᵥ x) at hp
      have h' : (F A)^2 ≤ (x ⬝ᵥ x) * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
        simpa only [F,dotProduct,pow_two] using hCS
      rw [hx, one_mul] at h'
      rw [hx, mul_one] at hp
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ((sq_abs _).le.trans (h'.trans hp))
    have hleft (A : Mat d) : F (Q*A)=lam*F A := by
      dsimp only [F]
      rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec x Q,← Matrix.mulVec_transpose,
        show Qᵀ = Q from hsym,heig,smul_dotProduct,smul_eq_mul]
    have hz : F (H 0)=1 := by simpa only [H,horizontalRecurrenceLevel_zero,F,one_mulVec] using hx
    have ho : F (H 1)=lam := by
      change F (horizontalRecurrenceLevel f 1 v) = _
      rw [horizontalRecurrenceLevel_one]
      change x ⬝ᵥ (Q *ᵥ x) = _
      rw [heig,dotProduct_smul,smul_eq_mul,hx,mul_one]
    have hrec (n : ℕ) : lam*F (H (n+1))= F (H (n+2))+F (H n)+F (semicircleCollision f (n+1) v) := by
      rw [←hleft,horizontal_collision_recurrence]
      simp only [H,F,Matrix.add_mulVec,dotProduct_add]
    have hE : ∑ s ∈ Finset.Ico 1 J, |F (semicircleCollision f s v)| ≤ 1/2 :=
      (Finset.sum_le_sum fun s _ => hbound _).trans hc
    exact (not_le_of_gt hterminal) ((scalar_escape_sum hb hb' (show 2+b^2 ≤ |lam| by
      change 2+τ < |lam| at hbad; linarith) hJ (fun s => F (H s)) (fun s => F (semicircleCollision f s v)) hz ho hrec hE).trans (hbound _))
  have hf := QFBound_cfc hsym (f := id) (r := 2+τ) fun t ht => by
    rw [hHerm.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i,rfl⟩ := ht
    exact hev i
  rwa [cfc_id ℝ Q hHerm.isSelfAdjoint] at hf

end EllipsoidFitting.Window

end

/-! ## `critical_horizontal_short_moments` -/

section

/-! # High operator moments for horizontal collisions with bounded word cost

For a product with `2q` collision copies, every surviving Gaussian diagram
has dimension deficit at least `q`. The dimension factor can be kept intact
when the counts of trees and Wick diagrams are charged to the total word cost.
-/

open Filter MeasureTheory Matrix Topology
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Window.ShortCollision
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  CorePhysical ActualMixedCollision HorizontalJoin HorizontalChainMoments

/-- The survivor restriction on the actual centered and nonbacktracking copies
forces one unit of dimension loss for every pair of collision copies. -/
theorem survivor_deficit {q n d m : ℕ} (hd : 0< d) (f : DerivationTree →₀ ℝ)
    (X : SupportedOriginalWickInput f (2*q*(n+2))) (C flip : Fin (2*q) → Bool)
    (hsector : recoveredPatternSector X.trees C flip X.pattern)
    (hcenter : Disjoint (uniformBlockMarks (fun i => if C i then {none} else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) X.witness))
    (hl : actualWickLabelFactor X.trees d m X.pattern ≠ 0) :
    (q:ℤ) ≤ dimensionDeficit X.trees X.pattern := by
  let z := dimensionDeficit X.trees X.pattern
  have hz := dimensionDeficit_nonneg X.trees d X.pattern
    (overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness)
  have he : dimensionDeficit X.trees X.pattern=(z.toNat:ℤ) := (Int.toNat_of_nonneg hz).symm
  have hp := ActualOrientedIntervals.recoveredPatternSector_survivor_property
    (Dv:=∑ i,(Shapes X.trees i).vertexCount) f hd X C flip hsector hcenter hl he
    (fun i => Finset.single_le_sum (f:=fun i => (Shapes X.trees i).vertexCount) (fun i _ => Nat.zero_le _) (Finset.mem_univ i))
  let I := (encodeOrientedReferenceMarkedSurvivor (q:=q) hd ⟨X,hp⟩).1.2.1
  have hI : q ≤ I.val.val := I.property
  have hmax : I.val.val < z.toNat+1 := I.val.isLt
  omega

end EllipsoidFitting.Window.ShortCollision

end
