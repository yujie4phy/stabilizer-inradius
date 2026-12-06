import StabilizerInradius.Witnesses.Compactness
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Dualizing Pauli postselection: trace, normalized blocks and the zero case. -/

open scoped BigOperators Matrix
namespace StabilizerInradius

variable {n : ℕ}

/-- The two projectors in the paper correspond to s = 1 and s = −1. -/
noncomputable def jointOutcome (n : ℕ) (a : PauliLabel n) (s : ℝ) : Op n :=
  (1 / 2 : ℂ) • (1 + (s : ℂ) • pauli n a)

def signed (s : ℝ) : Prop := s = 1 ∨ s = -1

def sandwich (D A : Op n) : Op n := D * A * D

lemma outcome_hermitian (a : PauliLabel n) (s : ℝ) :
    (jointOutcome n a s).IsHermitian := by
  unfold Matrix.IsHermitian jointOutcome
  simp [Matrix.conjTranspose_smul, (pauli_hermitian n a).eq]

lemma outcome_square (a : PauliLabel n) {s : ℝ} (hs : signed s) :
    jointOutcome n a s * jointOutcome n a s = jointOutcome n a s := by
  rcases hs with rfl | rfl <;>
    simp [jointOutcome, mul_add, add_mul, pauli_square n a, smul_smul] <;> module

theorem sandwich_trace (A : Op n) (a : PauliLabel n) {s : ℝ} (hs : signed s) :
    (sandwich (jointOutcome n a s) A).trace =
      (A.trace + (s : ℂ) * (pauli n a * A).trace) / 2 := by
  unfold sandwich
  rw [Matrix.trace_mul_cycle, outcome_square a hs]
  simp only [jointOutcome, Matrix.smul_mul, add_mul, one_mul, Matrix.trace_smul,
    Matrix.trace_add, smul_eq_mul]
  ring

/-- The cone dual to the test projectors, before imposing trace one. -/
def testCone (S : Set (Op n)) (A : Op n) : Prop :=
  A.IsHermitian ∧ ∀ Q ∈ S, 0 ≤ (A * Q).trace.re

/-- The two operational properties used in dualizing a Pauli measurement. -/
structure PauliTests (S : Set (Op n)) : Prop where
  basis : ∀ i : BasisIndex n, Matrix.single i i 1 ∈ S
  postselect : ∀ Q ∈ S, ∀ (a : PauliLabel n) (s : ℝ), signed s →
    sandwich (jointOutcome n a s) Q = 0 ∨
    ∃ (p : ℝ) (R : Op n), 0 ≤ p ∧ R ∈ S ∧ sandwich (jointOutcome n a s) Q = (p : ℂ) • R

variable {S : Set (Op n)}

lemma testCone_trace_nonneg (ht : PauliTests S) {A : Op n} (h : testCone S A) :
    0 ≤ A.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  have h' := h.2 _ (ht.basis i)
  rw [Matrix.trace_mul_single] at h'
  change 0 ≤ (A i i * 1).re at h'
  simpa using h'

lemma testCone_sandwich (ht : PauliTests S) {A : Op n} (h : testCone S A)
    (a : PauliLabel n) {s : ℝ} (hs : signed s) :
    testCone S (sandwich (jointOutcome n a s) A) := by
  let D := jointOutcome n a s
  have hD := (outcome_hermitian a s).eq
  constructor
  · simp only [sandwich, Matrix.IsHermitian, Matrix.conjTranspose_mul, hD, h.1.eq, Matrix.mul_assoc]
  · intro Q hQ
    have hcycle : (sandwich D A * Q).trace = (A * sandwich D Q).trace := by
      unfold sandwich
      calc
        _ = (D * (A * D * Q)).trace := by simp only [Matrix.mul_assoc]
        _ = ((A * D * Q) * D).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    change 0 ≤ (sandwich D A * Q).trace.re
    rw [hcycle]
    rcases ht.postselect Q hQ a s hs with hzero | ⟨p, R, hp, hR, he⟩
    · change sandwich D Q = 0 at hzero
      simp [hzero]
    · change sandwich D Q = _ at he
      rw [he, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      exact mul_nonneg hp (h.2 R hR)

theorem testCone_coord_bound (ht : PauliTests S) {A : Op n} (h : testCone S A)
    (a : PauliLabel n) : |(pauli n a * A).trace.re| ≤ A.trace.re := by
  have hpos (s : ℝ) (hs : signed s) := testCone_trace_nonneg ht (testCone_sandwich ht h a hs)
  have hp := hpos 1 (Or.inl rfl)
  have hm := hpos (-1) (Or.inr rfl)
  rw [sandwich_trace A a (Or.inl rfl : signed 1)] at hp
  rw [sandwich_trace A a (Or.inr rfl : signed (-1))] at hm
  norm_num [Complex.add_re, Complex.div_ofNat_re] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma testCone_zero_of_trace_zero (ht : PauliTests S) {A : Op n} (h : testCone S A)
    (hz : A.trace.re = 0) : A = 0 := by
  have hc (a : PauliLabel n) : (A * pauli n a).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    apply Complex.ext
    · exact abs_nonpos_iff.mp ((testCone_coord_bound ht h a).trans hz.le)
    · exact trace_mul_im_zero (pauli_hermitian n a) h.1
  ext i j
  have hr := pauli_reconstruct n A i j
  simp only [hc, zero_mul, Finset.sum_const_zero] at hr
  exact (mul_eq_zero.mp hr.symm).resolve_left (pow_ne_zero _ (by norm_num))

/-- Eq. (blocks), including the case of an impossible outcome. -/
theorem witness_block (ht : PauliTests S) {A : Op n} (hA : A ∈ witnessSet S)
    (a : PauliLabel n) {s : ℝ} (hs : signed s) :
    let B := sandwich (jointOutcome n a s) A
    (B = 0 ∧ B.trace = 0) ∨ (0 < B.trace.re ∧ (B.trace.re⁻¹ : ℝ) • B ∈ witnessSet S) := by
  let B := sandwich (jointOutcome n a s) A
  have hB : testCone S B := testCone_sandwich ht ⟨hA.1, hA.2.2⟩ a hs
  have htB := testCone_trace_nonneg ht hB
  change (B = 0 ∧ B.trace = 0) ∨ (0 < B.trace.re ∧ (B.trace.re⁻¹ : ℝ) • B ∈ witnessSet S)
  rcases htB.eq_or_lt with hzero | hpos
  · have h := testCone_zero_of_trace_zero ht hB hzero.symm
    exact Or.inl ⟨h, by simp [h]⟩
  · refine Or.inr ⟨hpos, ?_, ?_, ?_⟩
    · simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hB.1.eq]
    · have him := trace_mul_im_zero hB.1 (Matrix.isHermitian_one (n := BasisIndex n) (α := ℂ))
      rw [mul_one] at him
      have hcast : (B.trace.re : ℂ) = B.trace := Complex.ext rfl (by simpa using him.symm)
      rw [Matrix.trace_smul, Complex.real_smul, Complex.ofReal_inv, hcast,
        inv_mul_cancel₀ (by intro z; rw [z] at hpos; exact lt_irrefl _ hpos)]
    · intro Q hQ
      rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hpos.le) (hB.2 _ hQ)

theorem compact_of_pauliTests (ht : PauliTests S) : IsCompact (witnessSet S) := by
  apply isCompact_pauli_witnessSet n
  intro A hA a
  simpa only [hA.2.1, Complex.one_re] using testCone_coord_bound ht ⟨hA.1,hA.2.2⟩ a

end StabilizerInradius
