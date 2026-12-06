import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-! The two inequalities for one Pauli in the proof of Lemma 2.
For the top eigenvector, t = x, k = y and (a,h,u) = (αₐ,θₐ,κₐ).
The same real-variable calculation applies to the opposite extremum. -/
namespace StabilizerInradius

/-- Eq. (S4) (eq:eigA). At the positive extremum the two inequalities read
x|αₐ − θₐ| ≤ xαₐθₐ − κₐ and |x(αₐ − θₐ) − yθₐ| ≤ y.
The input bounds are the quadratic-form estimates for the two Pauli outcomes. -/
theorem eqS4_pauli_inequalities {t k a h u : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    (ha : -1 ≤ a ∧ a ≤ 1) (hh : -1 ≤ h ∧ h ≤ 1)
    (hlo : (t+k)*h^2-k ≤ u)
    (hp : t+u+2*t*h ≤ t*(1+a)*(1+h))
    (hm : t+u-2*t*h ≤ t*(1-a)*(1-h)) :
    t*|a-h| ≤ t*a*h-u ∧ |t*(a-h)-k*h| ≤ k := by
  have upper : t*(a-h) ≤ t*a*h-u := by nlinarith only [hm]
  have lower : -(t*(a-h)) ≤ t*a*h-u := by nlinarith only [hp]
  constructor
  · rcases le_total h a with hle | hle
    · rwa [abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith only [lower]
  · apply abs_le.mpr
    constructor
    · by_cases he : h = -1
      · subst h
        nlinarith only [mul_nonneg ht (show 0 ≤ a+1 by linarith only [ha.1]), hk]
      · have hpos : 0 < 1+h := by linarith only [lt_of_le_of_ne hh.1 (Ne.symm he)]
        apply le_of_mul_le_mul_right _ hpos
        nlinarith only [lower, hlo]
    · by_cases he : h = 1
      · subst h
        nlinarith only [mul_nonneg ht (sub_nonneg.mpr ha.2), hk]
      · have hpos := sub_pos.mpr (lt_of_le_of_ne hh.2 he)
        apply le_of_mul_le_mul_right _ hpos
        nlinarith only [upper, hlo]

/-- Multiply the second bound in (S4) by |αₐ − θₐ| and use the first.
The resulting squared Pauli coefficient is the term summed in PauliAverage. -/
theorem pauli_pointwise_square {t k a h u : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    (ha : -1 ≤ a ∧ a ≤ 1) (hh : -1 ≤ h ∧ h ≤ 1)
    (hlo : (t+k)*h^2-k ≤ u)
    (hp : t+u+2*t*h ≤ t*(1+a)*(1+h))
    (hm : t+u-2*t*h ≤ t*(1-a)*(1-h)) :
    t^2*(a-h)^2 ≤ k*(2*t*a*h-t*h^2-u) := by
  obtain ⟨habs, hslope⟩ := eqS4_pauli_inequalities ht hk ha hh hlo hp hm
  have hmul : (t*(a-h)-k*h)*(a-h) ≤ k*|a-h| := calc
    _ ≤ |(t*(a-h)-k*h)*(a-h)| := le_abs_self _
    _ = |t*(a-h)-k*h| * |a-h| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hslope (abs_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left hmul ht, mul_le_mul_of_nonneg_left habs hk]

end StabilizerInradius
