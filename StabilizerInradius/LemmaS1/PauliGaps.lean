import StabilizerInradius.Witnesses.NormalizedBlocks
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The two moment inequalities obtained by adding the gaps for the two Pauli outcomes. -/
open scoped BigOperators Matrix
open StabilizerInradius

namespace StabilizerInradius
namespace Moment

variable {n : ℕ}
noncomputable abbrev coeff (A : Op n) (a : PauliLabel n) := (pauli n a * A).trace.re
noncomputable abbrev block (A : Op n) (a : PauliLabel n) (s : ℝ) := sandwich (jointOutcome n a s) A
/-- In Lemma S1 the gap for outcome s is rₐˢ = γ(tₐˢ)² − Tr[(Aₐˢ)²]. -/
noncomputable def gap (A : Op n) (a : PauliLabel n) (s : ℝ) :=
  purity A * (block A a s).trace.re ^ 2 - purity (block A a s)
noncomputable def remainder (A : Op n) := purity A • A - A^2

lemma real_parseval (A B : Op n) (hA : A.IsHermitian) :
    ∑ a, coeff A a * coeff B a = (2:ℝ)^n * (A*B).trace.re := by
  have d : (2:ℂ)^n = ((2:ℝ)^n : ℝ) := by norm_cast
  have h := congrArg Complex.re (eqS1_pauli_parseval n A B)
  simpa only [Complex.re_sum, d, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    trace_mul_im_zero (pauli_hermitian _ _) hA, zero_mul, sub_zero] using h

lemma sandwich_square_trace (D A : Op n) (hD : D*D = D) :
    (sandwich D A * sandwich D A).trace = ((A*D)*(A*D)).trace := by
  unfold sandwich
  calc
    _ = (D*(A*(D*D)*A*D)).trace := by simp only [Matrix.mul_assoc]
    _ = ((A*D*A*D)*D).trace := by rw [hD, Matrix.trace_mul_comm]
    _ = _ := by simp only [Matrix.mul_assoc, hD]

private lemma square_expansion (A P : Op n) :
    (((A*(1+P))*(A*(1+P))).trace) =
      (A*A).trace + 2*(P*(A*A)).trace + ((P*A)*(P*A)).trace := by
  have h1 : (A * (A * P)).trace = (P * (A*A)).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle' A A P
  have h2 : (A*P*A).trace = (P*(A*A)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm A (P*A), Matrix.mul_assoc]
  have h3 : ((A*P)*(A*P)).trace = ((P*A)*(P*A)).trace := by
    rw [Matrix.mul_assoc A P (A*P), Matrix.trace_mul_comm A (P*(A*P))]
    simp only [Matrix.mul_assoc]
  simp only [mul_add, add_mul, mul_one, Matrix.trace_add, h1, h2, h3]
  ring

lemma four_block_purity (A : Op n) (a : PauliLabel n) {s : ℝ} (hs : signed s) :
    4 * purity (block A a s) = purity A + 2*s * coeff (A^2) a +
      ((pauli n a*A)*(pauli n a*A)).trace.re := by
  let P := (s:ℂ) • pauli n a
  have h := square_expansion A P
  have hc : 4 * ((block A a s)*(block A a s)).trace = ((A*(1+P))*(A*(1+P))).trace := by
    rw [sandwich_square_trace _ _ (outcome_square a hs)]
    simp only [jointOutcome, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_smul,
      smul_eq_mul, P]
    ring
  rw [h] at hc
  have hr := congrArg Complex.re hc
  rcases hs with rfl | rfl <;>
    simpa [P, pow_two, purity, coeff, Complex.mul_re] using hr

lemma block_trace_re {A : Op n} (hA : A ∈ W n) (a : PauliLabel n) {s : ℝ} (hs : signed s) :
    (block A a s).trace.re = (1+s*coeff A a)/2 := by
  rw [witness_block_trace hA a hs, Matrix.trace_mul_comm A (pauli n a)]
  simp [coeff, Complex.div_ofNat_re, Complex.add_re]

lemma gap_nonneg {A : Op n} (hA : A ∈ W n) (hm : ∀ B ∈ W n, purity B ≤ purity A)
    (a : PauliLabel n) {s : ℝ} (hs : signed s) : 0 ≤ gap A a s := by
  let B := block A a s
  rcases eq10_normalized_pauli_block hA a hs with ⟨hz,_⟩ | ⟨hp, hmem⟩
  · change B=0 at hz
    change 0 ≤ purity A * B.trace.re ^ 2 - purity B
    simp [hz, purity]
  · change 0 < B.trace.re at hp
    have h := hm _ hmem
    change purity (B.trace.re⁻¹ • B) ≤ purity A at h
    have he : purity (B.trace.re⁻¹ • B) = B.trace.re⁻¹ ^ 2 * purity B := by
      simp only [purity, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Complex.smul_re, smul_eq_mul, pow_two]; ring
    rw [he, inv_pow] at h
    have hb := mul_le_mul_of_nonneg_left h (sq_nonneg B.trace.re)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), one_mul] at hb
    change 0 ≤ purity A * B.trace.re ^ 2 - purity B
    linarith only [hb]

lemma remainder_hermitian {A : Op n} (h : A.IsHermitian) : (remainder A).IsHermitian := by
  unfold remainder Matrix.IsHermitian
  simp [Matrix.conjTranspose_smul, h.eq, Matrix.conjTranspose_pow]

lemma coeff_remainder (A : Op n) (a : PauliLabel n) :
    coeff (remainder A) a = purity A * coeff A a - coeff (A^2) a := by
  simp only [remainder, coeff, mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, Complex.smul_re, smul_eq_mul]

/-- Expansion before Eq. (S6). Adding the two gaps gives
2rₐ = γαₐ² − Tr(APₐAPₐ). Their difference is wₐ = Tr[Pₐ(γA − A²)]. -/
lemma gap_pair {A : Op n} (hA : A ∈ W n) (a : PauliLabel n) :
    2*(gap A a 1 + gap A a (-1)) =
        purity A * coeff A a ^ 2 - ((pauli n a*A)*(pauli n a*A)).trace.re ∧
      gap A a 1 - gap A a (-1) = coeff (remainder A) a := by
  have hp := four_block_purity A a (Or.inl rfl : signed 1)
  have hm := four_block_purity A a (Or.inr rfl : signed (-1))
  simp only [gap, block_trace_re hA a (Or.inl rfl : signed 1),
    block_trace_re hA a (Or.inr rfl : signed (-1)), coeff_remainder]
  constructor <;> nlinarith only [hp, hm]

lemma sum_sandwiched (A : Op n) (ht : A.trace=1) :
    ∑ a, ((pauli n a*A)*(pauli n a*A)).trace.re = (2:ℝ)^n := by
  have e : ∑ a, ((pauli n a*A)*(pauli n a*A)).trace =
      (∑ a, pauli n a*A*pauli n a*A).trace := by
    simp only [Matrix.trace_sum, Matrix.mul_assoc]
  rw [← Finset.sum_mul, eqS1_pauli_twirl, ht] at e
  have d : (2:ℂ)^n = ((2:ℝ)^n : ℝ) := by norm_cast
  simpa only [mul_one, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul, ht, d,
    Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re e

lemma remainder_pair (A : Op n) :
    (A * remainder A).trace.re = purity A ^ 2 - (A^3).trace.re := by
  simp only [remainder, mul_sub, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_sub,
    Complex.sub_re, Complex.smul_re, smul_eq_mul, purity]
  rw [show A*A^2=A^3 by noncomm_ring, pow_two]

lemma block_purity_nonneg {A : Op n} (hA : A.IsHermitian) (a : PauliLabel n) (s : ℝ) :
    0 ≤ purity (block A a s) := by
  have hb : (block A a s).IsHermitian := by
    simp only [block, sandwich, Matrix.IsHermitian, Matrix.conjTranspose_mul,
      (outcome_hermitian a s).eq, hA.eq, Matrix.mul_assoc]
  rw [purity_eq_sum _ hb]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

/-- Scalar estimate for the two branches. Here t and u are their probabilities,
and b and c are the squared Hilbert–Schmidt norms of their blocks. -/
private lemma two_gap_budget {g t u b c k : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hp : t + u = 1) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbet : b ≤ g * t^2) (hgam : c ≤ g * u^2)
    (hk : |k| ≤ Real.sqrt b + Real.sqrt c) :
    (g*t^2-b) + (g*u^2-c) ≤ g - k^2 := by
  have hbt : Real.sqrt b ≤ Real.sqrt g * t := by
    calc
      _ ≤ Real.sqrt (g * t^2) := Real.sqrt_le_sqrt hbet
      _ = _ := by rw [Real.sqrt_mul hg, Real.sqrt_sq ht]
  have hcu : Real.sqrt c ≤ Real.sqrt g * u := by
    calc
      _ ≤ Real.sqrt (g * u^2) := Real.sqrt_le_sqrt hgam
      _ = _ := by rw [Real.sqrt_mul hg, Real.sqrt_sq hu]
  have hcross := mul_le_mul hbt hcu (Real.sqrt_nonneg c) (mul_nonneg (Real.sqrt_nonneg g) ht)
  have hs := sq_le_sq' ((neg_abs_le k).trans' (neg_le_neg hk)) ((le_abs_self k).trans hk)
  have hg2 := Real.sq_sqrt hg
  have hgprod : (Real.sqrt g * t)*(Real.sqrt g*u) = g*(t*u) := by
    calc _ = (Real.sqrt g)^2*(t*u) := by ring
         _ = _ := by rw [hg2]
  rw [hgprod] at hcross
  have htug : g*t^2 + g*u^2 + 2*(g*(t*u)) = g := by
    calc _ = g*(t+u)^2 := by ring
         _ = g := by rw [hp]; ring
  nlinarith only [hcross, hs, Real.sq_sqrt hb, Real.sq_sqrt hc, htug]

/-- Eq. (S6) (eq:gapsums). Write d = 2ⁿ, γ = Tr(A²) and rₐ = rₐ⁺ + rₐ⁻.
The difference wₐ = rₐ⁺ − rₐ⁻ is the Pauli coefficient of γA − A². Then

  Σₐ rₐ = d(γ² − 1)/2,
  Σₐ αₐwₐ = d[γ² − Tr(A³)],
  Σₐ wₐ² = d Tr[(γA − A²)²].

These identities already hold for an arbitrary normalized witness. Maximality
enters when the proof of Eq. (S5) uses nonnegativity of the two gaps. -/
theorem eqS6_pauli_gap_sums {n : ℕ} {A : Op n} (hA : A ∈ W n) :
    let r := fun a => gap A a 1 + gap A a (-1)
    let w := fun a => coeff (remainder A) a
    2 * ∑ a, r a = (2:ℝ)^n * (purity A ^ 2 - 1) ∧
    (∑ a, coeff A a * w a) = (2:ℝ)^n * (purity A^2 - (A^3).trace.re) ∧
    (∑ a, w a ^ 2) = (2:ℝ)^n * purity (remainder A) := by
  let r (a : PauliLabel n) := gap A a 1 + gap A a (-1)
  let w (a : PauliLabel n) := coeff (remainder A) a
  have hrsum : 2 * ∑ a, r a = (2:ℝ)^n * (purity A ^ 2-1) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ a, (purity A * (coeff A a)^2 - ((pauli n a*A)*(pauli n a*A)).trace.re) :=
        Finset.sum_congr rfl fun a _ => (gap_pair hA a).1
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sandwiched A hA.2.1]
        simp_rw [pow_two (coeff A _)]
        rw [real_parseval A A hA.1]
        unfold purity
        ring
  have hpair : ∑ a, coeff A a * w a = (2:ℝ)^n * (purity A^2 - (A^3).trace.re) := by
    exact (real_parseval A (remainder A) hA.1).trans (by rw [remainder_pair])
  have hwsq : ∑ a, w a ^ 2 = (2:ℝ)^n * purity (remainder A) := by
    simp only [pow_two, w, purity]
    exact real_parseval _ _ (remainder_hermitian hA.1)
  exact ⟨hrsum, hpair, hwsq⟩

end Moment

open Moment

/-- Proof of Eq. (S5) from Eq. (S6) and the block estimate |x−y| ≤ ‖Aₐ⁺‖₂ + ‖Aₐ⁻‖₂.
The first sum uses αₐwₐ ≤ rₐ, and the second uses wₐ² ≤ [γ − (x−y)²]rₐ. -/
theorem moments_of_max {n : ℕ} {A : Op n} (hA : A ∈ W n)
    (hm : ∀ B ∈ W n, purity B ≤ purity A) {x y : ℝ}
    (hspread : ∀ a : PauliLabel n, |x-y| ≤
      Real.sqrt (purity (Moment.block A a 1)) + Real.sqrt (purity (Moment.block A a (-1)))) :
    (purity A ^ 2 + 1)/2 ≤ (A^3).trace.re ∧
    purity (purity A • A - A^2) ≤ (purity A ^ 2-1)/2 * (purity A-(x-y)^2) := by
  let r (a : PauliLabel n) := gap A a 1 + gap A a (-1)
  let w (a : PauliLabel n) := coeff (remainder A) a
  have hp (a : PauliLabel n) := gap_nonneg hA hm a (Or.inl rfl : signed 1)
  have hn (a : PauliLabel n) := gap_nonneg hA hm a (Or.inr rfl : signed (-1))
  have hr (a : PauliLabel n) : 0 ≤ r a := add_nonneg (hp a) (hn a)
  have hw (a : PauliLabel n) : |w a| ≤ r a := by
    change |coeff (remainder A) a| ≤ gap A a 1 + gap A a (-1)
    rw [← (gap_pair hA a).2]
    exact abs_le.mpr ⟨by linarith only [hp a], by linarith only [hn a]⟩
  obtain ⟨hrsum, hpair, hwsq⟩ :
      2 * ∑ a, r a = (2:ℝ)^n * (purity A ^ 2 - 1) ∧
      (∑ a, coeff A a * w a) = (2:ℝ)^n * (purity A^2 - (A^3).trace.re) ∧
      (∑ a, w a ^ 2) = (2:ℝ)^n * purity (remainder A) := eqS6_pauli_gap_sums hA
  have dpos : (0:ℝ) < 2^n := by positivity
  constructor
  · have hpoint (a : PauliLabel n) : coeff A a * w a ≤ r a := by
      calc
        _ ≤ |coeff A a * w a| := le_abs_self _
        _ = |coeff A a| * |w a| := abs_mul _ _
        _ ≤ 1 * r a := mul_le_mul (witness_pauli_coordinate hA a) (hw a) (abs_nonneg _) zero_le_one
        _ = r a := one_mul _
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpoint a)
    rw [hpair] at h
    apply (mul_le_mul_iff_right₀ dpos).mp
    nlinarith only [hrsum, h]
  · have hg : 0 ≤ purity A := by
      rw [purity_eq_sum _ hA.1]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hcap (a : PauliLabel n) : r a ≤ purity A - (x-y)^2 := by
      let t (s : ℝ) := (block A a s).trace.re
      have hta := block_trace_re hA a (Or.inl rfl : signed 1)
      have htb := block_trace_re hA a (Or.inr rfl : signed (-1))
      have ha := abs_le.mp (witness_pauli_coordinate hA a)
      change -1 ≤ coeff A a ∧ coeff A a ≤ 1 at ha
      have hta0 : 0 ≤ t 1 := by dsimp [t]; rw [hta]; linarith only [ha.1]
      have htb0 : 0 ≤ t (-1) := by dsimp [t]; rw [htb]; linarith only [ha.2]
      have hsum : t 1 + t (-1) = 1 := by dsimp [t]; rw [hta, htb]; ring
      exact two_gap_budget hg hta0 htb0 hsum (block_purity_nonneg hA.1 a 1)
        (block_purity_nonneg hA.1 a (-1)) (sub_nonneg.mp (hp a)) (sub_nonneg.mp (hn a)) (hspread a)
    have hpoint (a : PauliLabel n) : w a ^ 2 ≤ (purity A-(x-y)^2)*r a := by
      calc
        _ = |w a| * |w a| := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _), pow_two]
        _ ≤ r a * r a := mul_self_le_mul_self (abs_nonneg _) (hw a)
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcap a) (hr a)
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpoint a)
    rw [hwsq, ← Finset.mul_sum] at h
    have hr' : ∑ a, r a = (2:ℝ)^n * (purity A^2-1)/2 := by linarith only [hrsum]
    rw [hr'] at h
    apply (mul_le_mul_iff_right₀ dpos).mp
    change (2:ℝ)^n * purity (remainder A) ≤ _
    linarith only [h]

end StabilizerInradius
