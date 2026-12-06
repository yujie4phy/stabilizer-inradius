import StabilizerInradius.Theorem2.CubicMoment
import StabilizerInradius.Theorem2.QuarticMoment
import StabilizerInradius.Theorem2.Equality

/-! Proof of Theorem 2 following Lemma S1. Write the spectrum as x, −y and the
remaining zᵢ. Eq. (S5) and x ≤ x⋆ force γ = 2 and zᵢ = 0 for every i. -/

open scoped BigOperators

namespace StabilizerInradius

/-- The hypotheses are the trace, squared trace, extremal ordering, upper endpoint bound,
and the two moment inequalities in the manuscript. The conclusion identifies
every eigenvalue with multiplicity. In the n-qubit application, m = 2^n - 2. -/
theorem spectrum_from_moments {m : ℕ} (z : Fin m → ℝ) {γ x y : ℝ}
    (htrace : x + (-y) + (∑ i, z i) = 1)
    (hsq : γ = x ^ 2 + y ^ 2 + ∑ i, z i ^ 2)
    (hγ : 2 ≤ γ)
    (hminmax : -y ≤ x)
    (hordered : ∀ i, -y ≤ z i ∧ z i ≤ x)
    (hxcap : x ≤ xStar)
    (hcubic : (γ ^ 2 + 1) / 2 ≤ x ^ 3 + (-y) ^ 3 + ∑ i, z i ^ 3)
    (hquartic : x ^ 2 * (γ - x) ^ 2 + y ^ 2 * (γ + y) ^ 2 +
        (∑ i, z i ^ 2 * (γ - z i) ^ 2) ≤
        (γ ^ 2 - 1) / 2 * (γ - (x - y) ^ 2)) :
    γ = 2 ∧ x = xStar ∧ y = yStar ∧ ∀ i, z i = 0 := by
  obtain ⟨hx, hsmall⟩ :=
    cubic_moment_bounds_remaining_purity z hγ hsq hminmax (fun i => (hordered i).2) hcubic
  have hy := min_negative z htrace hx (fun i => (hordered i).1)
  have hbudget := intermediate_purity_upper_bound z hγ hsq hx hxcap hy hsmall hquartic
  -- A positive y and a nonnegative left side in the quartic estimate force y ≤ y⋆.
  have hycap : y ≤ yStar := by
    have hleft : 0 ≤ (1 / 2 + y) * (∑ i, z i ^ 2) :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg (z i))
    have hpos : 0 < Real.sqrt 3 * y := mul_pos (Real.sqrt_pos.2 (by norm_num)) hy
    by_contra! hlt
    exact (not_lt_of_ge (hleft.trans hbudget))
      (mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt))
  exact equality_forces_reference_spectrum z hγ hsq hx hxcap hy hycap hbudget

end StabilizerInradius
