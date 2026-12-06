import StabilizerInradius.Witnesses.Compactness
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Ring

/-! Evaluating the manuscript's traces in an orthonormal eigenbasis. -/
open scoped BigOperators Matrix
namespace StabilizerInradius

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

private theorem trace_conj (U : Matrix.unitaryGroup ι ℂ) (B : Matrix ι ι ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U B).trace = B.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

theorem trace_power_spectrum (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace.re = ∑ i, hA.eigenvalues i ^ k := by
  rw [← trace_conj (star hA.eigenvectorUnitary) (A ^ k), map_pow,
    hA.conjStarAlgAut_star_eigenvectorUnitary, Matrix.diagonal_pow, Matrix.trace_diagonal,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (((hA.eigenvalues i : ℂ) ^ k).re) = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- From Eq. (S5) to Eq. (S7). An eigenvector of A of eigenvalue λ has eigenvalue
λ(γ − λ) for γA − A². Squaring and tracing gives Σᵢ λᵢ²(γ − λᵢ)². -/
theorem trace_quartic_spectrum (hA : A.IsHermitian) (γ : ℝ) :
    (((γ : ℂ) • A - A ^ 2) ^ 2).trace.re =
      ∑ i, hA.eigenvalues i ^ 2 * (γ - hA.eigenvalues i) ^ 2 := by
  rw [← trace_conj (star hA.eigenvectorUnitary) (((γ : ℂ) • A - A ^ 2) ^ 2),
    map_pow, map_sub, map_smul, map_pow, hA.conjStarAlgAut_star_eigenvectorUnitary,
    Matrix.diagonal_pow, ← Matrix.diagonal_smul, Matrix.diagonal_sub,
    Matrix.diagonal_pow, Matrix.trace_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (((γ : ℂ) * (hA.eigenvalues i : ℂ) - (hA.eigenvalues i : ℂ)^2)^2).re = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    ← Complex.ofReal_pow, Complex.ofReal_re]
  ring

theorem purity_spectrum (hA : A.IsHermitian) :
    StabilizerInradius.purity A = ∑ i, hA.eigenvalues i ^ 2 := by
  simpa only [StabilizerInradius.purity, pow_two] using trace_power_spectrum hA 2

theorem trace_spectrum (hA : A.IsHermitian) :
    A.trace.re = ∑ i, hA.eigenvalues i := by
  simpa using trace_power_spectrum hA 1

/-- Purity at least two and trace one force both signs in the spectrum. -/
theorem extrema_signs (hA : A.IsHermitian) (hu hl : ι) (htr : A.trace = 1)
    (hp : 2 ≤ StabilizerInradius.purity A)
    (hext : ∀ i, hA.eigenvalues hl ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ hA.eigenvalues hu) :
    hA.eigenvalues hl < 0 ∧ 0 < hA.eigenvalues hu := by
  have ht : ∑ i, hA.eigenvalues i = 1 := by rw [← trace_spectrum hA, htr, Complex.one_re]
  rw [purity_spectrum hA] at hp
  constructor
  · by_contra! hn
    have hnn (i : ι) := hn.trans (hext i).1
    have hle (i : ι) : hA.eigenvalues i ≤ 1 :=
      (Finset.single_le_sum (f := hA.eigenvalues) (fun j _ => hnn j) (Finset.mem_univ i)).trans_eq ht
    have hsum := Finset.sum_le_sum (s := Finset.univ) (f := fun i => hA.eigenvalues i ^ 2)
      (g := hA.eigenvalues) (fun i _ => by
        simpa [pow_two] using mul_le_mul_of_nonneg_left (hle i) (hnn i))
    linarith
  · by_contra! hn
    have hsum := Finset.sum_nonpos (s := Finset.univ) (f := hA.eigenvalues)
      (fun i _ => (hext i).2.trans hn)
    linarith

theorem exists_distinct_extrema [Nontrivial ι] (f : ι → ℝ) :
    ∃ u l, u ≠ l ∧ ∀ j, f l ≤ f j ∧ f j ≤ f u := by
  classical
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  obtain ⟨l, _, hl⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  by_cases h : u = l
  · subst l
    obtain ⟨j, hj⟩ := exists_ne u
    exact ⟨u,j,Ne.symm hj,fun k =>
      ⟨(hu j (Finset.mem_univ _)).trans (hl k (Finset.mem_univ _)),hu k (Finset.mem_univ _)⟩⟩
  · exact ⟨u,l,h,fun k => ⟨hl k (Finset.mem_univ _), hu k (Finset.mem_univ _)⟩⟩

end StabilizerInradius
