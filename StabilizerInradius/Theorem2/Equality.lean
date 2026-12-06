import StabilizerInradius.Definitions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Equality in the final spectral comparison of Theorem 2. -/

open scoped BigOperators

namespace StabilizerInradius

/-- Final comparison in Theorem 2. Combine Σᵢ zᵢ² ≥ y⋆² − y² with the upper bound
after Eq. (S7) to obtain (1/2 − y)(y⋆ − y)² ≤ 0. Hence y = y⋆ and Σᵢ zᵢ² = 0. -/
theorem equality_forces_reference_spectrum {m : ℕ} (z : Fin m → ℝ) {γ x y : ℝ}
    (hγ : 2 ≤ γ)
    (hsq : γ = x ^ 2 + y ^ 2 + ∑ i, z i ^ 2)
    (hx : 1 < x) (hxcap : x ≤ xStar)
    (hy : 0 < y) (hycap : y ≤ yStar)
    (hbudget : (1 / 2 + y) * (∑ i, z i ^ 2) ≤
      Real.sqrt 3 * y * (yStar - y)) :
    γ = 2 ∧ x = xStar ∧ y = yStar ∧ ∀ i, z i = 0 := by
  have hsqrt : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hhalf : yStar < 1 / 2 := by
    unfold yStar
    nlinarith only [hsqrt, Real.sqrt_nonneg 3, sq_nonneg (Real.sqrt 3 - 2)]
  have hstar : xStar ^ 2 + yStar ^ 2 = 2 := by
    unfold xStar yStar
    nlinarith only [hsqrt]
  have hxSq : x ^ 2 ≤ xStar ^ 2 := by
    exact pow_le_pow_left₀ (by linarith) hxcap 2
  have hlower : yStar ^ 2 - y ^ 2 ≤ ∑ i, z i ^ 2 := by
    linarith only [hγ, hsq, hstar, hxSq]

  have hweight : 0 < 1 / 2 + y := by linarith
  have hcompare := (mul_le_mul_of_nonneg_left hlower hweight.le).trans hbudget
  have hfactor : (1 / 2 + y) * (yStar ^ 2 - y ^ 2) -
      Real.sqrt 3 * y * (yStar - y) = (1 / 2 - y) * (yStar - y) ^ 2 := by
    rw [show Real.sqrt 3 = 1 + 2 * yStar by unfold yStar; ring]
    ring
  have hyEq : y = yStar := by
    by_contra hne
    have hp := mul_pos (sub_pos.mpr (hycap.trans_lt hhalf))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))
    linarith only [hcompare, hfactor, hp]

  have hzero : (∑ i, z i ^ 2) = 0 := by
    have hub : (1 / 2 + y) * (∑ i, z i ^ 2) ≤ 0 := by
      simpa only [← hyEq, sub_self, mul_zero] using hbudget
    have hnonneg : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (z i))
    exact le_antisymm (le_of_not_gt (fun h => (not_lt_of_ge hub) (mul_pos hweight h))) hnonneg
  have hzEq (i : Fin m) : z i = 0 := by
    have hi : z i ^ 2 ≤ ∑ j, z j ^ 2 :=
      Finset.single_le_sum (f := fun j => z j ^ 2)
        (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
    rw [hzero] at hi
    nlinarith only [hi, sq_nonneg (z i)]
  have hγEq : γ = 2 := by
    rw [hzero, hyEq, add_zero] at hsq
    linarith only [hγ, hsq, hxSq, hstar]
  have hxEq : x = xStar := by
    have hxsqEq : x ^ 2 = xStar ^ 2 := by
      rw [hzero, hyEq, add_zero, hγEq] at hsq
      linarith only [hsq, hstar]
    apply le_antisymm hxcap
    by_contra! hlt
    have hp := mul_pos (sub_pos.mpr hlt) (show 0 < xStar + x by linarith)
    nlinarith only [hxsqEq, hp]
  exact ⟨hγEq, hxEq, hyEq, hzEq⟩

end StabilizerInradius
