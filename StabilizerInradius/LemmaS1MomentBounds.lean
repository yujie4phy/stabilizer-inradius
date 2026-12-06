import StabilizerInradius.LemmaS1.ProjectedEigenvectors
import StabilizerInradius.LemmaS1.PauliGaps
import StabilizerInradius.Algebra.SpectralTraces
import StabilizerInradius.Witnesses.Extrema

/-! Supplemental Lemma S1 (lem:moments). The two moment bounds are Eq. (S5).
The indices u and l select eigenvalues x and −y, so their sum in Lean is x − y. -/

namespace StabilizerInradius

/-- Lemma S1, Eq. (S5) (eq:moments). For any maximizer of γ = Tr(A²),

  Tr(A³) ≥ (γ² + 1)/2,
  Tr[(γA − A²)²] ≤ (γ² − 1)[γ − (x − y)²]/2.

The norm estimate for the two Pauli blocks supplies |x − y| in the second inequality. -/
theorem lemmaS1_moment_bounds {n : ℕ} {A : Op (n+1)} (hA : A ∈ W (n+1))
    (hmax : ∀ B ∈ W (n+1), purity B ≤ purity A) (u l : BasisIndex (n+1))
    (hext : ∀ j, hA.1.eigenvalues l ≤ hA.1.eigenvalues j ∧ hA.1.eigenvalues j ≤ hA.1.eigenvalues u) :
    (purity A ^ 2 + 1)/2 ≤ (A^3).trace.re ∧
    ((((purity A : ℂ) • A - A^2)^2).trace.re) ≤
       (purity A ^ 2 - 1)/2 * (purity A - (hA.1.eigenvalues u + hA.1.eigenvalues l)^2) := by
  have hs := extrema_signs hA.1 u l hA.2.1 (two_le_maximizer_purity hmax) hext
  have spread := block_hs_spread hA.1 u l (fun j => (hext j).1) (fun j => (hext j).2) hs.1.le hs.2.le
  obtain ⟨hc,hq⟩ := moments_of_max hA hmax (x := hA.1.eigenvalues u) (y := -hA.1.eigenvalues l)
    (by simpa only [sub_neg_eq_add, Moment.block] using spread)
  refine ⟨hc, ?_⟩
  simpa only [sub_neg_eq_add, ← Complex.coe_smul, StabilizerInradius.purity, pow_two] using hq

end StabilizerInradius
