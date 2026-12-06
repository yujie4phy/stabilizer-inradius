import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace StabilizerInradius

/-- Once the top eigenvalue exceeds one, trace one forces a negative eigenvalue. -/
theorem min_negative {m : ℕ} (z : Fin m → ℝ) {x y : ℝ}
    (htrace : x + -y + ∑ i, z i = 1)
    (hx : 1 < x) (hzmin : ∀ i, -y ≤ z i) : 0 < y := by
  by_contra! hy
  have hsum : 0 ≤ ∑ i, z i := Finset.sum_nonneg fun i _ => by
    linarith [hzmin i]
  linarith

/-- Proof of Theorem 2 after Eq. (S5). The cubic bound gives x > 1 and
ε = γ − x² = y² + Σᵢ zᵢ² < 1/4. This bounds the coefficient of each zᵢ² in Eq. (S7). -/
theorem cubic_moment_bounds_remaining_purity {m : ℕ} (z : Fin m → ℝ) {γ x y : ℝ}
    (hγ : 2 ≤ γ) (hsq : γ = x^2 + y^2 + ∑ i, z i ^ 2)
    (hminmax : -y ≤ x) (hzmax : ∀ i, z i ≤ x)
    (hcub : (γ^2+1)/2 ≤ x^3 + (-y)^3 + ∑ i, z i ^ 3) :
    1 < x ∧ y^2 + ∑ i, z i ^ 2 < 1/4 := by
  -- Bounding each eigenvalue by x gives the upper bound x γ on the cubic moment.
  have hcube (t : ℝ) (ht : t ≤ x) : t^3 ≤ x * t^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg t)]
  have hsumcube : (∑ i, z i ^ 3) ≤ x * ∑ i, z i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hcube (z i) (hzmax i)
  have hmoment : (γ^2+1)/2 ≤ x * γ := by
    calc
      (γ^2+1)/2 ≤ x^3 + (-y)^3 + ∑ i, z i ^ 3 := hcub
      _ ≤ x^3 + x * (-y)^2 + x * ∑ i, z i ^ 2 := by
        linarith only [hcube (-y) hminmax, hsumcube]
      _ = x * γ := by rw [hsq]; ring
  have hx : 1 < x := by
    by_contra! hx'
    have hprod := mul_le_mul_of_nonneg_right hx' (show 0 ≤ γ by linarith)
    nlinarith only [hmoment, hprod, hγ, sq_nonneg (γ-2)]
  refine ⟨hx, ?_⟩

  let ε : ℝ := y^2 + ∑ i, z i ^ 2
  have hγsplit : γ = x^2 + ε := by dsimp [ε]; linarith only [hsq]
  have hsum_nonneg : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hzε (i : Fin m) : z i ^ 2 ≤ ε := by
    have hi : z i ^ 2 ≤ ∑ j, z j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
    dsimp [ε]
    linarith only [hi, sq_nonneg y]
  have hyε : (-y)^2 ≤ ε := by dsimp [ε]; nlinarith only [hsum_nonneg]

  -- 2 t³ ≤ t² + t⁴, and each remaining t satisfies t⁴ ≤ ε t².
  have htail (t : ℝ) (ht : t^2 ≤ ε) : 2*t^3 ≤ (1+ε)*t^2 := by
    nlinarith only [sq_nonneg (t*(1-t)), mul_le_mul_of_nonneg_right ht (sq_nonneg t)]
  have htail_sum : 2 * (∑ i, z i ^ 3) ≤ (1+ε) * ∑ i, z i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => htail (z i) (hzε i)
  have hsquare_sum : (1+ε) * ε = (1+ε) * y^2 + (1+ε) * ∑ i, z i ^ 2 := by
    dsimp [ε]
    ring
  have hlocal : (x^2+ε)^2+1 ≤ 2*x^3 + ε + ε^2 := by
    rw [hγsplit] at hcub
    nlinarith only [hcub, htail (-y) hyε, htail_sum, hsquare_sum]
  have hcomplete :
      (2*x^2-1)*(ε-1/4) + (x^2-x-1/2)^2 + (x-1)^2/2 ≤ 0 := by
    nlinarith only [hlocal]
  have hpositive : 0 < 2*x^2-1 := by nlinarith only [hx, sq_nonneg (x-1)]
  change ε < 1/4
  by_contra! hlarge
  have hnonneg := mul_nonneg hpositive.le (sub_nonneg.mpr hlarge)
  have hstrict : 0 < (x-1)^2 := sq_pos_of_pos (sub_pos.mpr hx)
  nlinarith only [hcomplete, hnonneg, sq_nonneg (x^2-x-1/2), hstrict]

end StabilizerInradius
