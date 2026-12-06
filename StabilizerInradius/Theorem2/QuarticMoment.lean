import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-! The quartic moment bounds the squared mass of the intermediate eigenvalues. -/

open scoped BigOperators

namespace StabilizerInradius

/-- Lower bound for each bracket on the left of Eq. (S7).
From y² + zᵢ² < 1/4 and γ ≥ 2 one gets (γ − zᵢ)² − (γ² − 1)/2 ≥ 1/2 + y. -/
private theorem quartic_coefficient {γ y u : ℝ} (hγ : 2 ≤ γ)
    (hsmall : y^2 + u^2 < 1/4) :
    (1/2 + y) + (γ^2 - 1)/2 ≤ (γ-u)^2 := by
  have hu : u < 1/2 := by
    by_contra! hn
    have hp : 0 ≤ (u-1/2) * (u+1/2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hp, hsmall, sq_nonneg y]
  have hgap : 1 ≤ γ - 2*u := by linarith
  have hgapSq : 1 ≤ (γ - 2*u)^2 := by
    nlinarith only [hgap, sq_nonneg (γ - 2*u - 1)]
  -- Expand the bracket as (γ−2u)²/2 + 1/2 − u².
  nlinarith only [hgapSq, hsmall, sq_nonneg (y - 1/2)]

/-- Upper bound on the right of Eq. (S7).
The contribution of the two endpoints is at most √3 y (y⋆ − y). -/
private theorem quartic_endpoints {γ x y : ℝ} (hγ : 2 ≤ γ)
    (hx : 1 < x) (hxcap : x ≤ (1 + Real.sqrt 3)/2) (hy : 0 < y) :
    (γ^2-1)*x*y - x^2*(γ-x)^2 - y^2*(γ+y)^2 ≤
      Real.sqrt 3 * y * ((Real.sqrt 3 - 1)/2-y) := by
  have hroot : (Real.sqrt (3 : ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  have hrootBound : Real.sqrt (3 : ℝ) < 2 := by
    nlinarith only [hroot, sq_nonneg (Real.sqrt 3 - 2)]
  have hxy : 0 ≤ x*y := mul_nonneg (by linarith) hy.le
  -- At fixed x,y the bracket is largest at γ = 2.
  have hbracket : γ^2 - 1 - 2*(γ-x)*(γ+y) ≤ 3 - 2*(2-x)*(2+y) := by
    have hp : 0 ≤ (γ-2)*(γ+2-2*x+2*y) :=
      mul_nonneg (by linarith) (by linarith only [hxcap, hrootBound, hγ, hy])
    nlinarith only [hp]
  -- x(2−x) is smallest at x⋆ on the interval [1,x⋆].
  have hxyCost : Real.sqrt 3 ≤ 2*x*(2-x) := by
    have hp : 0 ≤ ((1+Real.sqrt 3)/2-x)*((1+Real.sqrt 3)/2+x-2) :=
      mul_nonneg (by linarith only [hxcap]) (by linarith only [hx, hxcap])
    nlinarith only [hp, hroot]
  have hxterm : 3*x ≤ Real.sqrt 3 * (2 + (Real.sqrt 3 - 1)/2) := by
    nlinarith only [hxcap, hroot]
  calc
    _ ≤ (x*y)*(γ^2 - 1 - 2*(γ-x)*(γ+y)) := by
      nlinarith only [sq_nonneg (x*(γ-x) - y*(γ+y))]
    _ ≤ (x*y)*(3 - 2*(2-x)*(2+y)) := mul_le_mul_of_nonneg_left hbracket hxy
    _ ≤ _ := by
      have hfirst := mul_le_mul_of_nonneg_right hxterm hy.le
      have hsecond := mul_le_mul_of_nonneg_right hxyCost
        (show 0 ≤ y*(2+y) from mul_nonneg hy.le (by linarith))
      nlinarith only [hfirst, hsecond]

/-- Eq. (S7) (eq:spec), exactly as collected in the manuscript.

  Σᵢ zᵢ²[(γ − zᵢ)² − (γ² − 1)/2]
    ≤ (γ² − 1)xy − x²(γ − x)² − y²(γ + y)².

Write the second inequality of (S5) in an eigenbasis, replace
γ − (x−y)² by 2xy + Σᵢ zᵢ², and collect the zᵢ terms on the left. -/
theorem eqS7_intermediate_spectrum {m : ℕ} (z : Fin m → ℝ) {γ x y : ℝ}
    (hsq : γ = x^2 + y^2 + ∑ i, z i ^ 2)
    (hquart : x^2*(γ-x)^2 + y^2*(γ+y)^2 + (∑ i, z i ^ 2 * (γ-z i)^2) ≤
      (γ^2-1)/2 * (γ-(x-y)^2)) :
    (∑ i, z i ^ 2 * ((γ-z i)^2 - (γ^2-1)/2)) ≤
      (γ^2-1)*x*y - x^2*(γ-x)^2 - y^2*(γ+y)^2 := by
  have split : γ - (x-y)^2 = 2*x*y + (∑ i, z i ^ 2) := by nlinarith only [hsq]
  rw [split] at hquart
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  nlinarith only [hquart]

/-- Bounding the two sides of Eq. (S7) gives (1/2 + y) Σᵢ zᵢ² ≤ √3 y (y⋆ − y). -/
theorem intermediate_purity_upper_bound {m : ℕ} (z : Fin m → ℝ) {γ x y : ℝ}
    (hγ : 2 ≤ γ) (hsq : γ = x^2 + y^2 + ∑ i, z i ^ 2)
    (hx : 1 < x) (hxcap : x ≤ (1 + Real.sqrt 3)/2)
    (hy : 0 < y)
    (heps : y^2 + ∑ i, z i ^ 2 < 1/4)
    (hquart : x^2*(γ-x)^2 + y^2*(γ+y)^2 + (∑ i, z i ^ 2 * (γ-z i)^2) ≤
      (γ^2-1)/2 * (γ-(x-y)^2)) :
    (1/2+y)*(∑ i, z i ^ 2) ≤ Real.sqrt 3 * y * ((Real.sqrt 3 - 1)/2-y) := by
  have lower : (1/2+y) * (∑ i, z i ^ 2) ≤
      ∑ i, z i ^ 2 * ((γ-z i)^2 - (γ^2-1)/2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : z i ^ 2 ≤ ∑ j, z j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
    have hcoeff := quartic_coefficient hγ (show y^2 + z i ^ 2 < 1/4 by linarith only [hi, heps])
    rw [mul_comm (1/2+y)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hcoeff]) (sq_nonneg (z i))
  exact (lower.trans (eqS7_intermediate_spectrum z hsq hquart)).trans
    (quartic_endpoints hγ hx hxcap hy)

end StabilizerInradius
