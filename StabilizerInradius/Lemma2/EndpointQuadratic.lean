import StabilizerInradius.Algebra.HermitianForms

/-! The extremal eigenvalues give a lower bound on the squared Hilbert–Schmidt
distance from the extremizing witness to its signed top eigenprojector. -/
open scoped BigOperators Matrix
namespace StabilizerInradius
open Forms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {C : Matrix ι ι ℂ}

theorem minEig_neg_of_trace_lt_max (hC : C.IsHermitian) (h : C.trace.re < maxEig hC) :
    minEig hC < 0 := by
  by_contra! hmin
  obtain ⟨j, hj⟩ := maxEig_attained hC
  have hall (i : ι) := hmin.trans (min_le_eigenvalue hC i)
  have hsum := Finset.single_le_sum (f := hC.eigenvalues) (fun i _ => hall i) (Finset.mem_univ j)
  have htr : C.trace.re = ∑ i, hC.eigenvalues i := by simpa using trace_pow_eq_sum hC 1
  rw [htr, hj] at h
  exact (not_lt_of_ge hsum) h

/-- End of Lemma 2. At the positive extremum, Tr[(A − |φ⟩⟨φ|)²] ≥ (x−1)² + y².
Comparing this with the Pauli average gives 2x² − 2x − 1 ≤ 0. The opposite
extremum gives 2y² + 2y − 1 ≤ 0. In signed form these read 2t² ≤ 2τt + 1. -/
theorem endpoint_finishing (hC : C.IsHermitian) {τ t : ℝ} (hτ : τ^2=1)
    (htr : C.trace.re=τ) (ht : 0<t) (htτ : τ<t) (hmax : maxEig hC=t)
    (hav : t^2*((C^2).trace.re+1-2*τ*t) ≤ (-minEig hC)*(2*τ*t^2-t-τ)) :
    t ≤ (τ + Real.sqrt 3)/2 := by
  have hneg : minEig hC < 0 :=
    minEig_neg_of_trace_lt_max hC (by simpa only [htr, hmax] using htτ)
  obtain ⟨u, hu⟩ := maxEig_attained hC
  obtain ⟨l, hl⟩ := minEig_attained hC
  have hlu : u ≠ l := by
    intro he
    rw [he, ← hl, hmax] at hu
    linarith
  have hsq : t^2 + (minEig hC)^2 ≤ (C^2).trace.re := by
    rw [trace_pow_eq_sum hC, ← hmax, hu, hl]
    calc
      _ = ∑ i ∈ {u,l}, hC.eigenvalues i ^ 2 := by simp [hlu]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  have hs : 2*(t-τ)*(-minEig hC) ≤ (C^2).trace.re+1-2*τ*t := by
    nlinarith only [hsq, hτ, sq_nonneg (t-τ+minEig hC)]
  have kpos : 0 < -minEig hC := neg_pos.mpr hneg
  have hfac : 2*τ*t^2-t-τ = (t-τ)*(2*τ*t+1) := by
    linear_combination (2*t)*hτ
  rw [hfac] at hav
  have hh := (mul_le_mul_of_nonneg_left hs (sq_nonneg t)).trans hav
  have hbound : 2*t^2 ≤ 2*τ*t+1 := by
    apply (mul_le_mul_iff_right₀ (mul_pos kpos (sub_pos.mpr htτ))).mp
    linarith only [hh]
  have hsqrt : Real.sqrt 3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  by_contra! hgt
  have hmore : Real.sqrt 3 < 2*t-τ := by linarith only [hgt]
  have hstrict := sq_lt_sq' (by linarith only [hmore, Real.sqrt_nonneg 3]) hmore
  nlinarith only [hsqrt,hτ,hbound,hstrict]

end StabilizerInradius
