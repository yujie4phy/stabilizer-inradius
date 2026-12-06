import StabilizerInradius.Lemma2.PauliAverage
import StabilizerInradius.Lemma2.ExtremalWitness
import StabilizerInradius.Lemma2.EndpointQuadratic

/-! Sharp eigenvalue bounds for the normalized witnesses. The compact family
τ W treats the largest eigenvalue of A and of −A by the same argument. -/
open scoped BigOperators Matrix
open Matrix StabilizerInradius StabilizerInradius.Forms
namespace StabilizerInradius

private lemma plus_outcome {n : ℕ} (a : PauliLabel n) :
    jointOutcome n a 1 = plus (pauli n a) := by
  ext i j
  norm_num [jointOutcome,plus,Matrix.smul_apply,Complex.real_smul]
  ring

private lemma minus_outcome {n : ℕ} (a : PauliLabel n) :
    jointOutcome n a (-1) = minus (pauli n a) := by
  ext i j
  norm_num [jointOutcome,minus,plus,Matrix.smul_apply,Complex.real_smul]
  ring

/-- The signed spectral ceiling. Setting τ to +1 or −1 gives the two
endpoints in the paper. -/
theorem signed_eigen_ceiling {n : ℕ} {B : Op (n+1)} (hB : B ∈ W (n+1))
    {τ : ℝ} (hs : signed τ) (i : BasisIndex (n+1)) :
    τ * hB.1.eigenvalues i ≤ (τ + Real.sqrt 3)/2 := by
  let _ : Nonempty (BasisIndex (n+1)) := ⟨zeroString (n+1)⟩
  have hτ : τ^2=1 := by rcases hs with rfl | rfl <;> norm_num
  have hroot : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
  obtain ⟨A, hA, v,t,hv,heig,hcap⟩ := signed_global_extreme n τ
  apply (eigen_bound_of_qf hB.1 (hcap B hB) i).trans
  by_cases ht : 0 < t
  · by_cases htτ : τ < t
    · let C : Op (n+1) := τ • A
      have hC : C.IsHermitian := by
        simp only [C,IsHermitian, conjTranspose_smul, star_trivial, hA.1.eq]
      have htr : C.trace.re = τ := by
        simp [C, Matrix.trace_smul, hA.2.1, Complex.real_smul]
      have hmax : maxEig hC = t := by
        apply le_antisymm
        · obtain ⟨j,hj⟩ := maxEig_attained hC
          rw [hj]
          have h := hcap A hA ⇑(hC.eigenvectorBasis j)
          change qf C _ ≤ _ at h
          simpa only [qf_eigenvector, normSq_eigenvector, mul_one] using h
        · have h := qf_le_max C hC v
          rwa [qf_of_eigen C v t heig, hv, mul_one,mul_one] at h
      have hk := minEig_neg_of_trace_lt_max hC (by rw [htr,hmax]; exact htτ)
      have hcoef (a : PauliLabel (n+1)) :
          τ * (pauli (n+1) a*C).trace.re = (pauli (n+1) a*A).trace.re := by
        simp only [C, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, ← mul_assoc, ← pow_two, hτ, one_mul]
      apply endpoint_finishing hC hτ htr ht htτ hmax
      apply averaged_endpoint hC hτ htr ht.le (neg_nonneg.mpr hk.le) v hv heig
      · intro z
        simpa using min_le_qf C hC z
      · intro a
        simpa only [hcoef] using witness_pauli_coordinate hA a
      · intro a
        rw [hcoef]
        simpa only [C,plus_outcome,one_mul] using signed_block_cap hA τ t hcap a (Or.inl rfl : signed 1) v
      · intro a
        rw [hcoef]
        simpa only [C,minus_outcome,neg_one_mul,sub_eq_add_neg] using signed_block_cap hA τ t hcap a (Or.inr rfl : signed (-1)) v
    · rcases hs with rfl | rfl <;> linarith
  · rcases hs with rfl | rfl <;> linarith

/-- Lemma 2 (lem:eig). Every eigenvalue λ of every A ∈ W satisfies
−y⋆ ≤ λ ≤ x⋆, where x⋆ = (1 + √3)/2 and y⋆ = (√3 − 1)/2.
The two signs of the preceding theorem give the two endpoints. -/
theorem lemma2_eigenvalue_bounds {n : ℕ} {A : Op (n+1)} (hA : A ∈ W (n+1))
    (i : BasisIndex (n+1)) :
    -StabilizerInradius.yStar ≤ hA.1.eigenvalues i ∧ hA.1.eigenvalues i ≤ StabilizerInradius.xStar := by
  have hp := signed_eigen_ceiling hA (Or.inl rfl : signed 1) i
  have hm := signed_eigen_ceiling hA (Or.inr rfl : signed (-1)) i
  constructor
  · unfold StabilizerInradius.yStar
    linarith
  · simpa only [one_mul,StabilizerInradius.xStar] using hp

end StabilizerInradius
