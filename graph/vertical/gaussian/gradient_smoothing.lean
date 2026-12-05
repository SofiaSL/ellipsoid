import graph.vertical.original_source_ibp
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-!
# Gradient smoothing

This module collects the following parts, each in its own section:

- `polynomial_energy`
- `first_projection`
- `gradient_smoothing`
-/

/-! ## `polynomial_energy` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GaussianPolynomialEnergy
open MPInsertion.GaussianIBP

abbrev SamplePoly (d m : ℕ) := MvPolynomial (Fin m × Fin d) ℝ

theorem integrable_eval {d m : ℕ} (P : SamplePoly d m) :
    Integrable (fun v : Fin m → Fin d → ℝ =>
      MvPolynomial.eval (fun x => v x.1 x.2) P) (gaussianSample d m) :=
  IsPolyFn.integrable ⟨P, fun _ => rfl⟩

noncomputable def expectation (d m : ℕ) : SamplePoly d m →ₗ[ℝ] ℝ where
  toFun P := ∫v : Fin m → Fin d → ℝ,
    MvPolynomial.eval (fun x => v x.1 x.2) P ∂gaussianSample d m
  map_add' P Q := by
    simp only [map_add]
    exact integral_add (integrable_eval P) (integrable_eval Q)
  map_smul' c P := by
    simp only [MvPolynomial.smul_eval, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul c _

theorem expectation_X_mul {d m : ℕ} (i : Fin m × Fin d) (P : SamplePoly d m) :
    expectation d m (MvPolynomial.X i * P) =
      (d : ℝ)⁻¹ * expectation d m (MvPolynomial.pderiv i P) := by
  simpa only [expectation, LinearMap.coe_mk, AddHom.coe_mk, map_mul,
    MvPolynomial.eval_X] using integral_sample_coordinate_mul_eval i P

theorem pderiv_comm {d m : ℕ} (i j : Fin m × Fin d) (P : SamplePoly d m) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j P) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  by_cases hij : i = j
  · subst j; rfl
  have hji : j ≠ i := Ne.symm hij
  ext s
  simp only [MvPolynomial.coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply,
    ite_eq_right hij, ite_eq_right hji, Nat.add_zero]
  rw [show s + Finsupp.single i 1 + Finsupp.single j 1 =
    s + Finsupp.single j 1 + Finsupp.single i 1 by abel]
  ring

end EllipsoidFitting.Graph.GaussianPolynomialEnergy

end

/-! ## `first_projection` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GaussianPolynomialEnergy

theorem expectation_nonneg {d m : ℕ} (P : SamplePoly d m)
    (hP : ∀v : Fin m → Fin d → ℝ,
      0 ≤ MvPolynomial.eval (fun x => v x.1 x.2) P) :
    0 ≤ expectation d m P :=
  integral_nonneg hP

@[simp] theorem expectation_C {d m : ℕ} (c : ℝ) :
    expectation d m (MvPolynomial.C c) = c := by
  simp [expectation]

@[simp] theorem expectation_one {d m : ℕ} :
    expectation d m 1 = 1 := by
  simpa only [map_one] using (expectation_C (d := d) (m := m) 1)

theorem expectation_X_mul_X {d m : ℕ} (i j : Fin m × Fin d) :
    expectation d m (MvPolynomial.X i * MvPolynomial.X j) =
      if i = j then (d : ℝ)⁻¹ else 0 := by
  rw [expectation_X_mul, MvPolynomial.pderiv_X]
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

/-- Bessel's inequality for the actual normalized sample coordinates.
The bound is independent of the number of rows and columns. -/
theorem first_projection_energy_le {d m : ℕ} (P : SamplePoly d m) :
    ∑i : Fin m × Fin d, (expectation d m (MvPolynomial.X i * P)) ^ 2 ≤
      (d : ℝ)⁻¹ * expectation d m (P ^ 2) := by
  by_cases hd : d = 0
  · subst d; simp
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  let c : Fin m × Fin d → ℝ := fun i =>
    expectation d m (MvPolynomial.X i * P)
  let Z : SamplePoly d m := ∑i, c i • MvPolynomial.X i
  have hZP : expectation d m (Z * P) = ∑i, (c i) ^ 2 := by
    dsimp [Z]
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    change c i * c i = c i ^ 2
    ring
  have hZZ : expectation d m (Z ^ 2) = (d : ℝ)⁻¹ * ∑i, (c i) ^ 2 := by
    dsimp [Z]
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, map_sum, map_smul, smul_eq_mul, expectation_X_mul_X]
    simp only [mul_ite, mul_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring
  have he : (P - (d : ℝ) • Z) ^ 2 =
      P ^ 2 - (2 * (d : ℝ)) • (Z * P) + (d : ℝ) ^ 2 • (Z ^ 2) := by
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow, map_ofNat]
    ring
  have hn := expectation_nonneg ((P - (d : ℝ) • Z) ^ 2)
    (fun _ => by simp only [map_pow]; positivity)
  rw [he, map_add, map_sub, map_smul, map_smul, hZP, hZZ] at hn
  simp only [smul_eq_mul] at hn
  have hdinv : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hdR.ne'
  have hcancel : (d : ℝ) ^ 2 * ((d : ℝ)⁻¹ * ∑i, c i ^ 2) =
      (d : ℝ) * ∑i, c i ^ 2 := by
    calc
      _ = ((d : ℝ) * (d : ℝ)⁻¹) * ((d : ℝ) * ∑i, c i ^ 2) := by ring
      _ = _ := by rw [hdinv, one_mul]
  rw [hcancel] at hn
  have hmain : (d : ℝ) * (∑i, c i ^ 2) ≤ expectation d m (P ^ 2) := by
    linarith
  change (∑i, c i ^ 2) ≤ _
  calc
    _ ≤ expectation d m (P ^ 2) / (d : ℝ) :=
      (le_div_iff₀ hdR).mpr (by convert hmain using 1; ring)
    _ = _ := by ring

theorem first_projection_hilbert_energy_le {d m : ℕ} {A : Type*}
    [Fintype A] (P : A → SamplePoly d m) :
    ∑a, ∑i : Fin m × Fin d,
      (expectation d m (MvPolynomial.X i * P a)) ^ 2 ≤
      (d : ℝ)⁻¹ * expectation d m (∑a, (P a) ^ 2) := by
  calc
    _ ≤ ∑a, (d : ℝ)⁻¹ * expectation d m ((P a) ^ 2) :=
      Finset.sum_le_sum fun a _ => first_projection_energy_le (P a)
    _ = _ := by rw [← Finset.mul_sum, map_sum]

theorem expectation_pow_le {d m : ℕ} (P : SamplePoly d m)
    (hP : ∀v : Fin m → Fin d → ℝ,
      0 ≤ MvPolynomial.eval (fun x => v x.1 x.2) P) (q : ℕ) :
    (expectation d m P) ^ q ≤ expectation d m (P ^ q) := by
  simpa only [expectation, LinearMap.coe_mk, AddHom.coe_mk, map_pow,
    Function.comp_apply] using
    (convexOn_pow q (𝕜 := ℝ)).map_integral_le
      (continuous_pow q).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall hP) (integrable_eval P)
      (by change Integrable (fun v : Fin m → Fin d → ℝ =>
            (MvPolynomial.eval (fun x => v x.1 x.2) P) ^ q) _
          simpa only [map_pow] using integrable_eval (P ^ q))

/-- A high-moment form of the first Gaussian projection estimate, with
the same dimension-free constant. -/
theorem first_projection_hilbert_moment_le {d m : ℕ} {A : Type*}
    [Fintype A] (P : A → SamplePoly d m) (q : ℕ) :
    (∑a, ∑i : Fin m × Fin d,
      (expectation d m (MvPolynomial.X i * P a)) ^ 2) ^ q ≤
      ((d : ℝ)⁻¹) ^ q * expectation d m ((∑a, (P a) ^ 2) ^ q) := by
  calc
    _ ≤ ((d : ℝ)⁻¹ * expectation d m (∑a, (P a) ^ 2)) ^ q :=
      pow_le_pow_left₀ (by positivity) (first_projection_hilbert_energy_le P) q
    _ = ((d : ℝ)⁻¹) ^ q * (expectation d m (∑a, (P a) ^ 2)) ^ q :=
      mul_pow _ _ q
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (expectation_pow_le (∑a, (P a) ^ 2)
        (fun _ => by simp only [map_sum, map_pow]; positivity) q) (by positivity)

end EllipsoidFitting.Graph.GaussianPolynomialEnergy

end

/-! ## `gradient_smoothing` -/

section

open Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GaussianPolynomialEnergy

noncomputable def affineSamplePolynomial {d m : ℕ}
    (t s : ℝ) (x : Fin m → Fin d → ℝ) (P : SamplePoly d m) : SamplePoly d m :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.C (t * x i.1 i.2) + s • MvPolynomial.X i) P

theorem affineSamplePolynomial_eval {d m : ℕ}
    (t s : ℝ) (x y : Fin m → Fin d → ℝ) (P : SamplePoly d m) :
    MvPolynomial.eval (fun i => y i.1 i.2) (affineSamplePolynomial t s x P) =
      MvPolynomial.eval (fun i => t * x i.1 i.2 + s * y i.1 i.2) P := by
  unfold affineSamplePolynomial
  rw [MvPolynomial.map_eval₂Hom]
  simp only [map_add, MvPolynomial.eval_C, MvPolynomial.smul_eval,
    MvPolynomial.eval_X]
  have he : (MvPolynomial.eval (fun i : Fin m × Fin d => y i.1 i.2)).comp MvPolynomial.C =
      RingHom.id ℝ := by ext c; simp
  rw [he]
  rfl

/-- The first-moment Mehler identity and Gaussian Bessel give a
dimension-free high-moment bound for the full gradient tensor. The identity
is an explicit hypothesis here; the source-specific theorem supplies it. -/
theorem gradient_moment_le_of_first_moment {d m : ℕ} {A : Type*}
    [Fintype A] (P : A → SamplePoly d m) (x : Fin m → Fin d → ℝ)
    (t s : ℝ) (D q : ℕ)
    (hfirst : ∀a (i : Fin m × Fin d),
      expectation d m (MvPolynomial.X i * affineSamplePolynomial t s x (P a)) =
        (d : ℝ)⁻¹ * s * t ^ D *
          MvPolynomial.eval (fun j => x j.1 j.2) (MvPolynomial.pderiv i (P a))) :
    (((d : ℝ)⁻¹ * s * t ^ D) ^ 2) ^ q *
        (∑a, ∑i : Fin m × Fin d,
          (MvPolynomial.eval (fun j => x j.1 j.2) (MvPolynomial.pderiv i (P a))) ^ 2) ^ q ≤
      ((d : ℝ)⁻¹) ^ q * expectation d m
        ((∑a, (affineSamplePolynomial t s x (P a)) ^ 2) ^ q) := by
  have h := first_projection_hilbert_moment_le
    (fun a => affineSamplePolynomial t s x (P a)) q
  simp_rw [hfirst, mul_pow] at h
  simp_rw [← Finset.mul_sum] at h
  simpa only [mul_pow] using h

end EllipsoidFitting.Graph.GaussianPolynomialEnergy

end
