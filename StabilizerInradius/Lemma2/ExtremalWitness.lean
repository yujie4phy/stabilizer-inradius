import StabilizerInradius.Algebra.HermitianForms
import StabilizerInradius.Witnesses.Extrema

open scoped BigOperators Matrix
open Matrix StabilizerInradius StabilizerInradius.Forms
namespace StabilizerInradius

/-- Proof of Lemma 2 using Eq. (10). At the positive extremum the operator inequality
is Aₐ⁺ ≤ x tₐ⁺ Πₐ⁺ and likewise for the minus outcome. Here it is tested on v;
the sign τ also covers the opposite spectral extremum. -/
theorem signed_block_cap {n : ℕ} {A : Op n} (hA : A ∈ W n) (τ t : ℝ)
    (hcap : ∀ B ∈ W n, ∀ u, qf (τ • B) u ≤ t * normSq u)
    (a : PauliLabel n) {s : ℝ} (hs : signed s) (v : BasisIndex n → ℂ) :
    let D := jointOutcome n a s
    qf (block D (τ • A)) v ≤ t * ((1 + s * (pauli n a * A).trace.re)/2) * qf D v := by
  let D := jointOutcome n a s
  let B := sandwich D A
  let b := B.trace.re
  have hb : b = (1+s*(pauli n a*A).trace.re)/2 := by
    dsimp [b,B,D]
    rw [sandwich_trace A a hs, hA.2.1]
    simp [Complex.add_re, Complex.div_ofNat_re]
  have hD : D.IsHermitian := outcome_hermitian a s
  have hd : D*D = D := outcome_square a hs
  have hDV : D *ᵥ (D *ᵥ v) = D *ᵥ v := by rw [mulVec_mulVec, hd]
  have hB : qf B (D *ᵥ v) = qf B v := by
    change qf (block D A) (D *ᵥ v) = qf (block D A) v
    simp only [qf_block hD, hDV]
  have hComm : block D (τ • A) = τ • B := by simp only [block, B, sandwich, Matrix.mul_smul, Matrix.smul_mul]
  change qf (block D (τ • A)) v ≤ _ * qf D v
  rw [←hb, hComm, qf_smul]
  rcases eq10_normalized_pauli_block hA a hs with ⟨hz,_⟩ | ⟨hp,hw⟩
  · change B = 0 at hz
    have hb0 : b = 0 := by simp [b,hz]
    simp [hz,hb0,qf]
  · change 0 < b at hp
    change b⁻¹ • B ∈ W n at hw
    have h := hcap _ hw (D *ᵥ v)
    rw [qf_smul,qf_smul,hB,normSq_projection hD hd] at h
    calc
      τ * qf B v = b*(τ*(b⁻¹*qf B v)) := by field_simp
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h hp.le]

/-- A unit eigenpair attaining the largest eigenvalue over all signed witnesses.
The opposite endpoint is handled by choosing τ = −1. -/
theorem signed_global_extreme (n : ℕ) (τ : ℝ) :
    ∃ (A : Op (n+1)), A ∈ W (n+1) ∧
    ∃ (v : BasisIndex (n+1) → ℂ) (t : ℝ),
      normSq v = 1 ∧ (τ • A) *ᵥ v = t • v ∧
      ∀ B ∈ W (n+1), ∀ u, qf (τ • B) u ≤ t * normSq u := by
  let _ : Nonempty (BasisIndex (n+1)) := ⟨zeroString (n+1)⟩
  let V : Set (Op (n+1)) := (fun B => τ • B) '' (W (n+1))
  have hcont : Continuous (fun B : Op (n+1) => τ • B) := continuous_id.const_smul τ
  have hc : IsCompact V := (W_compact _).image hcont
  have hV : V.Nonempty := ⟨_,⟨_,referenceWitness_mem n,rfl⟩⟩
  have herm : ∀ C ∈ V, C.IsHermitian := by
    rintro _ ⟨B,hB,rfl⟩
    simp only [IsHermitian, conjTranspose_smul, star_trivial, hB.1.eq]
  obtain ⟨_, _, ⟨C,v⟩, hCv, hmax⟩ := exists_spectral_extrema hc hV herm
  obtain ⟨⟨⟨A,hA,rfl⟩, hv⟩, hEv⟩ := hCv
  refine ⟨A,hA,v,rayleigh (τ • A) v,?_,hEv,?_⟩
  · change (∑ i, ‖v i‖ ^ 2) = 1 at hv
    simpa only [normSq_eq_sum, ← Complex.sq_norm] using hv
  · intro B hB u
    have hb : τ • B ∈ V := ⟨B,hB,rfl⟩
    apply qf_le_of_eigenvalues_le (herm _ hb) _ _ u
    intro i
    have he := (hmax _ (eigenvector_mem_unitEigenpairs hb (herm _ hb) i)).2
    simpa only [rayleigh_eigenvector] using he

/-- Converting the global quadratic ceiling into a statement about the
eigenvalues of the original unsigned witness. -/
lemma eigen_bound_of_qf {n : ℕ} {A : Op n} (hA : A.IsHermitian) {τ t : ℝ}
    (hcap : ∀ u, qf (τ • A) u ≤ t*normSq u) (i : BasisIndex n) :
    τ * hA.eigenvalues i ≤ t := by
  have h := hcap ⇑(hA.eigenvectorBasis i)
  simpa only [qf_smul, qf_eigenvector, normSq_eigenvector, mul_one] using h

end StabilizerInradius
