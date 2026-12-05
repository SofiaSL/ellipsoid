import graph.offdiag.schur.endpoint.protected
import Mathlib.Data.List.FinRange
import graph.offdiag.schur.singleton.row_exclusion

/-!
# Protected root gap composition

This module collects the following parts, each in its own section:

- `protected_all_copy_family`: INERT71. Actual ALL-copy protected singleton family. Every step uses an existing strict-interior fixed-length codec, keeping the full original numerical word, global NoLeading, centered crossing and a
- `protected_root_gap_kernel`: Protected endpoints leave a leading-tree root factor T. For a positive retained length k the whole kernel is T*(X*G)^k, where T is the actual finite-feature local-tree series and G is the actual indep
- `protected_root_gap_composition`: Finite actual protected-profile composition. B(L) is the true globally leading-free centered numerical mass, R(k) is its actual strict-interior-reduced mass. L=0 is kept separately. The only reindex i
-/

/-! ## `protected_all_copy_family` -/

section

/-! INERT71. Actual ALL-copy protected singleton family. Every step uses
an existing strict-interior fixed-length codec, keeping the full original
numerical word, global NoLeading, centered crossing and all earlier copy
row reductions. The terminal physical rows are DERIVED, including L=0. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength)
variable {j d m : ℕ}

noncomputable local instance allOriginalProtectedWordFintype (S : Finset (Fin j)) (L : Fin j→ℕ) :
    Fintype {X : EndpointNumericWord L S d m //LeadingFreeCentered L X.1} := Fintype.ofFinite _
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end

/-! ## `protected_root_gap_kernel` -/

section

/-! Protected endpoints leave a leading-tree root factor T.
For a positive retained length k the whole kernel is T*(X*G)^k,
where T is the actual finite-feature local-tree series and G is the
actual independent-gap series. The k=0 coefficient is T, not G. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram

private theorem protectedRoot_power_coeff_zero (T : PowerSeries ℝ) (γ : ℝ)
    (n r : ℕ) (hnr : n < r) :
    PowerSeries.coeff n ((PowerSeries.C γ*PowerSeries.X*T)^r)=0 := by
  have he : (PowerSeries.C γ*PowerSeries.X*T)^r=
      PowerSeries.X^r*(PowerSeries.C γ*T)^r := by rw [←mul_pow];congr 1;ring
  rw [he,PowerSeries.coeff_X_pow_mul',ite_eq_right (by omega)]

private theorem protectedRoot_subst_coeff (T F : PowerSeries ℝ) (γ : ℝ)
    (n L : ℕ) (hn : n ≤ L) :
    PowerSeries.coeff n (F.subst (PowerSeries.C γ*PowerSeries.X*T))=
      ∑r ∈ Finset.range (L+1),PowerSeries.coeff r F*
        PowerSeries.coeff n ((PowerSeries.C γ*PowerSeries.X*T)^r) := by
  have hA : PowerSeries.constantCoeff (PowerSeries.C γ*PowerSeries.X*T)=0 := by simp
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hA)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro r hr
  by_contra hnot
  have hnr : n < r := by
    have hL : ¬r < L+1 := fun hh=>hnot (Finset.mem_range.mpr hh)
    omega
  apply hr
  change PowerSeries.coeff r F*PowerSeries.coeff n ((PowerSeries.C γ*PowerSeries.X*T)^r)=0
  rw [protectedRoot_power_coeff_zero T γ n r hnr,mul_zero]

private theorem protectedRoot_mul_subst_coeff (T B F : PowerSeries ℝ) (γ : ℝ) (n : ℕ) :
    PowerSeries.coeff n (B*F.subst (PowerSeries.C γ*PowerSeries.X*T))=
      ∑r ∈ Finset.range (n+1),PowerSeries.coeff r F*
        PowerSeries.coeff n (B*(PowerSeries.C γ*PowerSeries.X*T)^r) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _=∑a ∈ Finset.range (n+1),∑r ∈ Finset.range (n+1),
      PowerSeries.coeff r F*(PowerSeries.coeff a B*
        PowerSeries.coeff (n-a) ((PowerSeries.C γ*PowerSeries.X*T)^r)) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [protectedRoot_subst_coeff T F γ (n-a) n (Nat.sub_le n a),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _=∑r ∈ Finset.range (n+1),∑a ∈ Finset.range (n+1),
      PowerSeries.coeff r F*(PowerSeries.coeff a B*
        PowerSeries.coeff (n-a) ((PowerSeries.C γ*PowerSeries.X*T)^r)) := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]

/-- The positive retained-length kernel has its genuine extra root T. -/
theorem protectedRoot_gap_kernel_identity (d m k : ℕ) (hk : 0 < k) :
    gramLocalTreeWeightSeries d m*(gramIndependentGapWeightSeries d m)^k=
      (gramLocalTreeWeightSeries d m)^(k+1)*
        (PowerSeries.mk (fun r=>(Nat.choose (k+r-1) (k-1) : ℝ))).subst
          (PowerSeries.C (2*(m : ℝ)*(d : ℝ)⁻¹^2)*PowerSeries.X*gramLocalTreeWeightSeries d m) := by
  have h := singletonForest_gap_power_identity d m (k-1)
  have he : k-1+1=k := by omega
  rw [he] at h
  have hchoose : (fun r=>(Nat.choose (k-1+r) (k-1) : ℝ))=
      (fun r=>(Nat.choose (k+r-1) (k-1) : ℝ)) := by
    funext r
    have hi : k-1+r=k+r-1 := by omega
    rw [hi]
  rw [hchoose] at h
  rw [h,pow_succ]
  ring

/-- Exact protected singleton/leading-tree convolution, positive k only.
Its binomial index is choose(k+r-1,k-1), corresponding to length L=k+r. -/
theorem protectedRoot_gap_kernel_coeff (d m k n : ℕ) (hk : 0 < k) :
    PowerSeries.coeff n (gramLocalTreeWeightSeries d m*(gramIndependentGapWeightSeries d m)^k)=
      ∑r ∈ Finset.range (n+1),(Nat.choose (k+r-1) (k-1) : ℝ)*
        (2*(m : ℝ)*(d : ℝ)⁻¹^2)^r*
          PowerSeries.coeff (n-r) ((gramLocalTreeWeightSeries d m)^(k+r+1)) := by
  rw [protectedRoot_gap_kernel_identity d m k hk,protectedRoot_mul_subst_coeff]
  apply Finset.sum_congr rfl
  intro r hr
  rw [PowerSeries.coeff_mk]
  have hrn : r ≤ n := by have hh:=Finset.mem_range.mp hr;omega
  let T := gramLocalTreeWeightSeries d m
  let γ := 2*(m : ℝ)*(d : ℝ)⁻¹^2
  have he : T^(k+1)*(PowerSeries.C γ*PowerSeries.X*T)^r=
      PowerSeries.C (γ^r)*(PowerSeries.X^r*T^(k+r+1)) := by
    rw [mul_pow,mul_pow,show (PowerSeries.C γ)^r=PowerSeries.C (γ^r)
      from (map_pow PowerSeries.C γ r).symm]
    rw [show k+r+1=(k+1)+r by omega,pow_add]
    ring
  change _*PowerSeries.coeff n (T^(k+1)*(PowerSeries.C γ*PowerSeries.X*T)^r)=_
  rw [he,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',ite_eq_left hrn]
  ring

/-- This is the exact series seen by the existing root-response Bessel
bound: the original retained k edges supply the X^k shift. -/
theorem protectedRoot_response_coeff (d m N k : ℕ) :
    PowerSeries.coeff N (gramLocalTreeWeightSeries d m*
      (PowerSeries.X*gramIndependentGapWeightSeries d m)^k)=
      if k ≤ N then PowerSeries.coeff (N-k)
        (gramLocalTreeWeightSeries d m*(gramIndependentGapWeightSeries d m)^k) else 0 := by
  rw [mul_pow]
  have he : gramLocalTreeWeightSeries d m*
      (PowerSeries.X^k*(gramIndependentGapWeightSeries d m)^k)=
        PowerSeries.X^k*(gramLocalTreeWeightSeries d m*(gramIndependentGapWeightSeries d m)^k) := by ring
  rw [he,PowerSeries.coeff_X_pow_mul']

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `protected_root_gap_composition` -/

section

/-! Finite actual protected-profile composition. B(L) is the
true globally leading-free centered numerical mass, R(k) is its actual
strict-interior-reduced mass. L=0 is kept separately. The only reindex
is a genuine finite triangle Equiv; no analytic or count hypothesis. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
variable {j d m : ℕ}

private def protectedRootTriangleEquiv (N : ℕ) :
    (ΣL : Fin N,Fin (L.val+1))≃(Σk : Fin N,Fin (N-k.val)) where
  toFun X:=⟨⟨X.2.val,by have hL:=X.1.isLt;have hk:=X.2.isLt;omega⟩,
    ⟨X.1.val-X.2.val,by
      change X.1.val-X.2.val< N-X.2.val
      have hL:=X.1.isLt
      have hk:=X.2.isLt
      omega⟩⟩
  invFun X:=⟨⟨X.1.val+X.2.val,by have hk:=X.1.isLt;have hr:=X.2.isLt;omega⟩,
    ⟨X.1.val,by change X.1.val< X.1.val+X.2.val+1;omega⟩⟩
  left_inv X:=by
    rcases X with ⟨L,k⟩
    apply Sigma.ext
    · apply Fin.ext;dsimp only;have hk:=k.isLt;omega
    · apply (Fin.heq_ext_iff (by dsimp only;have hk:=k.isLt;omega)).mpr
      rfl
  right_inv X:=by
    rcases X with ⟨k,r⟩
    apply Sigma.ext
    · rfl
    · apply (Fin.heq_ext_iff rfl).mpr
      dsimp only
      omega

private theorem protectedRoot_positive_coeff (d m N : ℕ) (k : Fin N) :
    PowerSeries.coeff (N-(k.val+1))
      (gramLocalTreeWeightSeries d m*(gramIndependentGapWeightSeries d m)^(k.val+1))=
      ∑r : Fin (N-k.val),(Nat.choose (k.val+1+r.val-1) k.val : ℝ)*
        (2*(m : ℝ)*(d : ℝ)⁻¹^2)^r.val*
          PowerSeries.coeff (N-(k.val+1)-r.val)
            ((gramLocalTreeWeightSeries d m)^(k.val+1+r.val+1)) := by
  have h := protectedRoot_gap_kernel_coeff d m (k.val+1) (N-(k.val+1)) (by omega)
  have he : N-(k.val+1)+1=N-k.val := by have hk:=k.isLt;omega
  rw [←Fin.sum_univ_eq_sum_range,he] at h
  simpa only [Nat.add_sub_cancel] using h

/-- The genuine protected-site transform on an arbitrary signed sequence.
Zero length has no singleton site; positive length L+1 has L sites. -/
noncomputable def protectedRootBinomialSequence (d m : ℕ) (f : ℕ→ℝ) : ℕ→ℝ
  | 0=>f 0
  | L+1=>∑k : Fin (L+1),(L.choose k.val : ℝ)*
      (2*(m : ℝ)*(d : ℝ)⁻¹^2)^(L-k.val)*f (k.val+1)

/-- Exact finite scalar composition for ANY sequence. The actual family
identities supply this sequence separately; no family identity is assumed
here. Both protected endpoint incidences and the k=0 root are retained. -/
theorem protectedRoot_finite_coefficient_composition (d m N : ℕ) (f : ℕ→ℝ) :
    (∑L : Fin (N+1),protectedRootBinomialSequence d m f L.val*
      PowerSeries.coeff (N-L.val) ((gramLocalTreeWeightSeries d m)^(L.val+1)))=
      ∑k : Fin (N+1),f k.val*PowerSeries.coeff N
        (gramLocalTreeWeightSeries d m*
          (PowerSeries.X*gramIndependentGapWeightSeries d m)^k.val) := by
  let T:=gramLocalTreeWeightSeries d m
  let γ : ℝ:=2*(m : ℝ)*(d : ℝ)⁻¹^2
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.sub_zero,Nat.zero_add,pow_one,pow_zero,mul_one,
    protectedRootBinomialSequence,Fin.val_succ]
  apply congrArg (fun x : ℝ=>f 0*PowerSeries.coeff N T+x)
  have hsource :
      (∑L : Fin N,(∑k : Fin (L.val+1),(L.val.choose k.val : ℝ)*
        γ^(L.val-k.val)*f (k.val+1))*
          PowerSeries.coeff (N-(L.val+1)) (T^(L.val+2)))=
      ∑X : (ΣL : Fin N,Fin (L.val+1)),
        (X.1.val.choose X.2.val : ℝ)*γ^(X.1.val-X.2.val)*f (X.2.val+1)*
          PowerSeries.coeff (N-(X.1.val+1)) (T^(X.1.val+2)) := by
    simp_rw [Finset.sum_mul]
    exact (Fintype.sum_sigma
      (fun X : (ΣL : Fin N,Fin (L.val+1))=>
        (X.1.val.choose X.2.val : ℝ)*γ^(X.1.val-X.2.val)*f (X.2.val+1)*
          PowerSeries.coeff (N-(X.1.val+1)) (T^(X.1.val+2)))).symm
  change (∑L : Fin N,(∑k : Fin (L.val+1),(L.val.choose k.val : ℝ)*
    γ^(L.val-k.val)*f (k.val+1))*
      PowerSeries.coeff (N-(L.val+1)) (T^(L.val+2)))=_
  rw [hsource]
  let K : (Σk : Fin N,Fin (N-k.val))→ℝ:=fun X=>
    (Nat.choose (X.1.val+1+X.2.val-1) X.1.val : ℝ)*γ^X.2.val*f (X.1.val+1)*
      PowerSeries.coeff (N-(X.1.val+1)-X.2.val) (T^(X.1.val+1+X.2.val+1))
  calc
    _=∑X : (ΣL : Fin N,Fin (L.val+1)),K (protectedRootTriangleEquiv N X) := by
      apply Finset.sum_congr rfl
      intro X _
      rcases X with ⟨L,k⟩
      have hk:=k.isLt
      have h1 : k.val+1+(L.val-k.val)-1=L.val := by omega
      have h2 : N-(k.val+1)-(L.val-k.val)=N-(L.val+1) := by omega
      have h3 : k.val+1+(L.val-k.val)+1=L.val+2 := by omega
      change (L.val.choose k.val : ℝ)*γ^(L.val-k.val)*f (k.val+1)*
        PowerSeries.coeff (N-(L.val+1)) (T^(L.val+2))=
          (Nat.choose (k.val+1+(L.val-k.val)-1) k.val : ℝ)*
            γ^(L.val-k.val)*f (k.val+1)*
              PowerSeries.coeff (N-(k.val+1)-(L.val-k.val))
                (T^(k.val+1+(L.val-k.val)+1))
      rw [h1,h2,h3]
    _=∑X : (Σk : Fin N,Fin (N-k.val)),K X :=
      (protectedRootTriangleEquiv N).sum_comp K
    _=_ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      rw [protectedRoot_response_coeff,ite_eq_left (by have hk:=k.isLt;omega),
        protectedRoot_positive_coeff,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      dsimp only [K,γ,T]
      ring

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end
