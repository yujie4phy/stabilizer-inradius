import StabilizerInradius.Witnesses.Compactness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Elementary Hermitian-matrix forms used in the manuscript's Pauli calculation.
Portions adapted for Lean 4.33 and the qubit Pauli family from
Chaossssssssss/lean_magic_witness, revision 1c302e2e41b8a54ffc2d98ecd80dd164654a10d8,
MatrixCore, MatrixTheory, PureState and BlockTrace (Apache License 2.0).
This module contains finite-dimensional linear algebra only. -/
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder
open Matrix
namespace StabilizerInradius.Forms
section
variable {n : Type*} [Fintype n]

/-- Real part of the quadratic form of a complex matrix. -/
def qf (A : Matrix n n ℂ) (x : n → ℂ) : ℝ := (star x ⬝ᵥ A *ᵥ x).re

/-- Squared Euclidean length, expressed without a choice of normed-space wrapper. -/
def normSq (x : n → ℂ) : ℝ := (star x ⬝ᵥ x).re

lemma normSq_nonneg (x : n → ℂ) : 0 ≤ normSq x := by
  simp only [normSq, dotProduct, Complex.re_sum, Pi.star_apply]
  exact Finset.sum_nonneg fun i _ => by
    simpa [Complex.normSq_apply, Complex.mul_re, Complex.star_def] using
      Complex.normSq_nonneg (x i)

lemma qf_add_matrix (A B : Matrix n n ℂ) (x : n → ℂ) :
    qf (A + B) x = qf A x + qf B x := by
  simp [qf, add_mulVec, dotProduct_add]

lemma qf_sub_matrix (A B : Matrix n n ℂ) (x : n → ℂ) :
    qf (A - B) x = qf A x - qf B x := by
  simp [qf, sub_mulVec, dotProduct_sub]

lemma qf_smul (t : ℝ) (A : Matrix n n ℂ) (x : n → ℂ) :
    qf (t • A) x = t * qf A x := by
  simp [qf, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]

lemma qf_one [DecidableEq n] (x : n → ℂ) : qf (1 : Matrix n n ℂ) x = normSq x := by
  simp [qf, normSq]

lemma qf_shift [DecidableEq n] (A : Matrix n n ℂ) (t : ℝ) (x : n → ℂ) :
    qf (A - t • 1) x = qf A x - t * normSq x := by
  rw [qf_sub_matrix, qf_smul, qf_one]

/-- The symmetric real mixed term. Hermiticity is not needed for this definition. -/
noncomputable def cross (A : Matrix n n ℂ) (x y : n → ℂ) : ℝ :=
  ((star x ⬝ᵥ A *ᵥ y).re + (star y ⬝ᵥ A *ᵥ x).re) / 2

lemma qf_add_smul (A : Matrix n n ℂ) (x y : n → ℂ) (t : ℝ) :
    qf A (x + t • y) = qf A x + 2 * t * cross A x y + t ^ 2 * qf A y := by
  simp [qf, cross, mulVec_add, mulVec_smul, star_add, star_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, Complex.real_smul]
  ring

lemma qf_add_vector (A : Matrix n n ℂ) (x y : n → ℂ) :
    qf A (x + y) = qf A x + 2 * cross A x y + qf A y := by
  simpa using qf_add_smul A x y 1

/-- Elementary nonnegative-quadratic discriminant argument, including the degenerate case. -/
lemma cross_sq_le_of_quadratic_nonneg (a b c : ℝ) (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ c + 2 * t * b + t ^ 2 * a) : b ^ 2 ≤ c * a := by
  by_cases ha0 : a = 0
  · by_cases hb : b = 0
    · simp [ha0, hb]
    · have ht := h (-(c + 1) / (2 * b))
      rw [ha0] at ht
      have he : c + 2 * (-(c + 1) / (2 * b)) * b +
          (-(c + 1) / (2 * b)) ^ 2 * 0 = -1 := by
        field_simp; ring
      rw [he] at ht
      norm_num at ht
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have ht := h (-b / a)
    have hp := mul_nonneg hap.le ht
    have he : a * (c + 2 * (-b / a) * b + (-b / a) ^ 2 * a) = c * a - b ^ 2 := by
      field_simp; ring
    rw [he] at hp
    linarith

/-- Cauchy–Schwarz for a positive semidefinite complex matrix quadratic form. -/
theorem qf_cauchy (A : Matrix n n ℂ) (hA : ∀ x, 0 ≤ qf A x) (x y : n → ℂ) :
    (cross A x y) ^ 2 ≤ qf A x * qf A y := by
  apply cross_sq_le_of_quadratic_nonneg (qf A y) (cross A x y) (qf A x) (hA y)
  intro t
  rw [← qf_add_smul]
  exact hA _
end
section
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma qf_conjugate {m : Type*} [Fintype m]
    (A : Matrix n n ℂ) (B : Matrix n m ℂ) (x : m → ℂ) :
    qf (Bᴴ * A * B) x = qf A (B *ᵥ x) := by
  simp only [qf, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]

lemma qf_diagonal (a : n → ℝ) (x : n → ℂ) :
    qf (diagonal fun i => (a i : ℂ)) x = ∑ i, a i * Complex.normSq (x i) := by
  simp only [qf, dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

omit [DecidableEq n] in
lemma normSq_eq_sum (x : n → ℂ) : normSq x = ∑ i, Complex.normSq (x i) := by
  simp only [normSq, dotProduct, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re, Complex.normSq_apply]

lemma normSq_unitary (U : Matrix.unitaryGroup n ℂ) (x : n → ℂ) :
    normSq ((U : Matrix n n ℂ) *ᵥ x) = normSq x := by
  have h := qf_conjugate (1 : Matrix n n ℂ) (U : Matrix n n ℂ) x
  simpa only [mul_one, ← star_eq_conjTranspose, Unitary.coe_star_mul_self, qf_one] using h.symm

lemma qf_spectral {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : n → ℂ) :
    qf A x = ∑ i, hA.eigenvalues i *
      Complex.normSq ((((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *ᵥ x) i) := by
  let U := hA.eigenvectorUnitary
  have hc := qf_conjugate (diagonal fun i => (hA.eigenvalues i : ℂ))
    ((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) x
  have he : A =
      (((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ))ᴴ *
      (diagonal fun i => (hA.eigenvalues i : ℂ)) *
      (((star U : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)) := by
    simpa only [RCLike.ofReal_eq_complex_ofReal, Unitary.conjStarAlgAut_apply, U, Function.comp_def, Unitary.coe_star, ← star_eq_conjTranspose, star_star] using hA.spectral_theorem
  calc
    _ = _ := congrArg (fun B => qf B x) he
    _ = _ := hc
    _ = _ := qf_diagonal _ _

lemma qf_le_of_eigenvalues_le {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (u : ℝ) (hu : ∀ i, hA.eigenvalues i ≤ u) (x : n → ℂ) :
    qf A x ≤ u * normSq x := by
  rw [qf_spectral hA]
  calc
    _ ≤ ∑ i, u * Complex.normSq
        ((((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *ᵥ x) i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hu i) (Complex.normSq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ← normSq_eq_sum, normSq_unitary]

lemma le_qf_of_le_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (u : ℝ) (hu : ∀ i, u ≤ hA.eigenvalues i) (x : n → ℂ) :
    u * normSq x ≤ qf A x := by
  rw [qf_spectral hA]
  calc
    _ = ∑ i, u * Complex.normSq
        ((((star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *ᵥ x) i) := by
      rw [← Finset.mul_sum, ← normSq_eq_sum, normSq_unitary]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hu i) (Complex.normSq_nonneg _)

omit [DecidableEq n] in
lemma normSq_euclidean (x : EuclideanSpace ℂ n) : normSq (⇑x) = ‖x‖ ^ 2 := by
  rw [normSq_eq_sum, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => (Complex.sq_norm _).symm

lemma normSq_eigenvector {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    normSq (⇑(hA.eigenvectorBasis i)) = 1 := by
  rw [normSq_euclidean, hA.eigenvectorBasis.orthonormal.1 i]
  norm_num

lemma qf_eigenvector {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    qf A (⇑(hA.eigenvectorBasis i)) = hA.eigenvalues i := hA.eigenvalues_eq i |>.symm

section Extremes
variable [Nonempty n]

noncomputable def maxEig {A : Matrix n n ℂ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

noncomputable def minEig {A : Matrix n n ℂ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues

lemma eigenvalue_le_max {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i ≤ maxEig hA := Finset.le_sup' _ (Finset.mem_univ i)

lemma min_le_eigenvalue {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    minEig hA ≤ hA.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)

lemma maxEig_attained {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ i, maxEig hA = hA.eigenvalues i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
  exact ⟨i, hi⟩

lemma minEig_attained {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ i, minEig hA = hA.eigenvalues i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
  exact ⟨i, hi⟩

lemma qf_le_max (A : Matrix n n ℂ) (hA : A.IsHermitian) (x : n → ℂ) :
    qf A x ≤ maxEig hA * normSq x := qf_le_of_eigenvalues_le hA _ (eigenvalue_le_max hA) x

lemma min_le_qf (A : Matrix n n ℂ) (hA : A.IsHermitian) (x : n → ℂ) :
    minEig hA * normSq x ≤ qf A x := le_qf_of_le_eigenvalues hA _ (min_le_eigenvalue hA) x
end Extremes
/-- Powers of a unitary conjugate, without assuming any matrices commute. -/
lemma unitary_conj_pow (U : Matrix.unitaryGroup n ℂ) (D : Matrix n n ℂ) (k : ℕ) :
    ((U : Matrix n n ℂ) * D * (star U : Matrix.unitaryGroup n ℂ)) ^ k =
    (U : Matrix n n ℂ) * D ^ k * (star U : Matrix.unitaryGroup n ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc, Unitary.coe_star]
    rw [← mul_assoc (star U : Matrix n n ℂ), Unitary.coe_star_mul_self, one_mul]

/-- All trace moments of a Hermitian matrix equal the corresponding power sums of its spectrum. -/
theorem trace_pow_eq_sum {A : Matrix n n ℂ} (hA : A.IsHermitian) (k : ℕ) :
    (trace (A ^ k)).re = ∑ i, (hA.eigenvalues i) ^ k := by
  have hp : A ^ k = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      (diagonal (fun i => (hA.eigenvalues i : ℂ))) ^ k *
      (star hA.eigenvectorUnitary : Matrix.unitaryGroup n ℂ) := by
    conv_lhs => rw [hA.spectral_theorem]
    simpa [Function.comp_def, Unitary.coe_star] using
      unitary_conj_pow hA.eigenvectorUnitary (diagonal fun i => (hA.eigenvalues i : ℂ)) k
  rw [hp, trace_mul_cycle, Unitary.coe_star, Unitary.coe_star_mul_self, one_mul,
    diagonal_pow, trace_diagonal]
  simp only [Pi.pow_apply, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Every eigenvalue is at most the Hilbert–Schmidt norm. -/
theorem eigenvalue_le_sqrt_trace_sq {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i ≤ Real.sqrt ((trace (A ^ 2)).re) := by
  rw [trace_pow_eq_sum hA]
  have hs : (hA.eigenvalues i) ^ 2 ≤ ∑ j, (hA.eigenvalues j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (hA.eigenvalues j)) (Finset.mem_univ i)
  have hn : 0 ≤ ∑ j, (hA.eigenvalues j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg (hA.eigenvalues j))
  have hr := Real.sq_sqrt hn
  have hr0 := Real.sqrt_nonneg (∑ j, (hA.eigenvalues j) ^ 2)
  nlinarith
end
section
variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def plus (P : Matrix n n ℂ) : Matrix n n ℂ := (1 / 2 : ℝ) • (1 + P)
noncomputable def minus (P : Matrix n n ℂ) : Matrix n n ℂ := plus (-P)

noncomputable def block (P A : Matrix n n ℂ) : Matrix n n ℂ := P * A * P

lemma plus_idempotent (P : Matrix n n ℂ) (hP : P * P = 1) : plus P * plus P = plus P := by
  simp only [plus, Matrix.smul_mul, Matrix.mul_smul,
    add_mul, mul_add, one_mul, mul_one, hP]
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]
  ring

lemma minus_idempotent (P : Matrix n n ℂ) (hP : P * P = 1) : minus P * minus P = minus P := by
  apply plus_idempotent
  simpa using hP

omit [Fintype n] in
lemma plus_hermitian {P : Matrix n n ℂ} (hP : P.IsHermitian) : (plus P).IsHermitian := by
  simp [IsHermitian, plus, conjTranspose_smul, hP.eq]

omit [Fintype n] in
lemma minus_hermitian {P : Matrix n n ℂ} (hP : P.IsHermitian) : (minus P).IsHermitian :=
  plus_hermitian hP.neg

omit [DecidableEq n] in
lemma qf_block {P : Matrix n n ℂ} (hP : P.IsHermitian) (A : Matrix n n ℂ) (x : n → ℂ) :
    qf (block P A) x = qf A (P *ᵥ x) := by
  simpa [block, hP.eq] using qf_conjugate A P x

lemma normSq_projection {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (hid : P * P = P) (x : n → ℂ) : normSq (P *ᵥ x) = qf P x := by
  have h := qf_conjugate (1 : Matrix n n ℂ) P x
  simpa [hP.eq, hid, qf_one] using h.symm

omit [Fintype n] in
lemma one_sub_plus (P : Matrix n n ℂ) : 1 - plus P = minus P := by
  ext i j
  simp [plus, minus, Matrix.smul_apply, Complex.real_smul]
  ring
noncomputable def rankOne (z : n → ℂ) : Matrix n n ℂ := fun i j => z i * star (z j)

omit [Fintype n] [DecidableEq n] in
lemma rankOne_hermitian (z : n → ℂ) : (rankOne z).IsHermitian := by
  ext i j
  simp [rankOne, conjTranspose_apply, mul_comm]

omit [DecidableEq n] in
lemma trace_mul_rankOne (A : Matrix n n ℂ) (z : n → ℂ) :
    trace (A * rankOne z) = star z ⬝ᵥ A *ᵥ z := by
  simp only [trace, diag_apply, Matrix.mul_apply, rankOne, dotProduct, mulVec,
    Finset.mul_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq n] in
lemma qf_im_zero {A : Matrix n n ℂ} (hA : A.IsHermitian) (z : n → ℂ) :
    (star z ⬝ᵥ A *ᵥ z).im = 0 := by
  rw [← trace_mul_rankOne]
  exact StabilizerInradius.trace_mul_im_zero hA (rankOne_hermitian z)

omit [DecidableEq n] in
lemma qf_complex {A : Matrix n n ℂ} (hA : A.IsHermitian) (z : n → ℂ) :
    star z ⬝ᵥ A *ᵥ z = Complex.ofReal (qf A z) := by
  apply Complex.ext
  · rfl
  · simpa using qf_im_zero hA z

lemma dot_self_complex (z : n → ℂ) :
    star z ⬝ᵥ z = Complex.ofReal (normSq z) := by
  simpa only [one_mulVec, qf_one] using qf_complex (isHermitian_one : (1 : Matrix n n ℂ).IsHermitian) z

omit [DecidableEq n] in
lemma rankOne_mulVec (z y : n → ℂ) :
    rankOne z *ᵥ y = (star z ⬝ᵥ y) • z := by
  ext i
  simp only [mulVec, dotProduct, rankOne, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma trace_rankOne (z : n → ℂ) : (trace (rankOne z)).re = normSq z := by
  simpa [qf, normSq] using congrArg Complex.re (trace_mul_rankOne (1 : Matrix n n ℂ) z)

lemma trace_rankOne_sq (z : n → ℂ) : (trace ((rankOne z) ^ 2)).re = (normSq z) ^ 2 := by
  rw [pow_two, trace_mul_rankOne, rankOne_mulVec, dotProduct_smul, dot_self_complex]
  simp [Complex.mul_re, pow_two]

omit [DecidableEq n] in
lemma hermitian_pair {A : Matrix n n ℂ} (hA : A.IsHermitian) (x y : n → ℂ) :
    (star x ⬝ᵥ A *ᵥ y).re = (star y ⬝ᵥ A *ᵥ x).re := by
  have h : star (star y ⬝ᵥ A *ᵥ x) = star x ⬝ᵥ A *ᵥ y := by
    rw [← star_dotProduct, star_mulVec, ← dotProduct_mulVec, hA.eq]
  have hr := congrArg Complex.re h
  simpa [Complex.star_def] using hr.symm

omit [DecidableEq n] in
lemma eigen_cross {A : Matrix n n ℂ} (hA : A.IsHermitian) (z y : n → ℂ) (l : ℝ)
    (hz : A *ᵥ z = l • z) : cross A z y = l * (star z ⬝ᵥ y).re := by
  rw [cross, hermitian_pair hA z y, hz]
  simp only [dotProduct_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have h : (star y ⬝ᵥ z).re = (star z ⬝ᵥ y).re := by
    have hh := congrArg Complex.re (star_dotProduct y z)
    simpa [Complex.star_def] using hh
  rw [h]
  ring

omit [DecidableEq n] in
lemma normSq_smul (t : ℝ) (z : n → ℂ) : normSq (t • z) = t ^ 2 * normSq z := by
  simp [normSq, star_smul, smul_dotProduct, dotProduct_smul, Complex.real_smul]
  ring

omit [DecidableEq n] in
lemma qf_smul_vector (A : Matrix n n ℂ) (t : ℝ) (z : n → ℂ) :
    qf A (t • z) = t ^ 2 * qf A z := by
  simp [qf, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, Complex.real_smul]
  ring

lemma normSq_involution {P : Matrix n n ℂ} (hP : P.IsHermitian) (hP2 : P * P = 1)
    (z : n → ℂ) : normSq (P *ᵥ z) = normSq z := by
  have h := qf_conjugate (1 : Matrix n n ℂ) P z
  simpa [hP.eq, hP2, qf_one] using h.symm

lemma involution_expectation {P : Matrix n n ℂ} (hP : P.IsHermitian) (hP2 : P * P = 1)
    (z : n → ℂ) (hz : normSq z = 1) : -1 ≤ qf P z ∧ qf P z ≤ 1 := by
  have hp := normSq_nonneg (z + P *ᵥ z)
  have hm := normSq_nonneg (z + (-1 : ℝ) • (P *ᵥ z))
  have hc : cross (1 : Matrix n n ℂ) z (P *ᵥ z) = qf P z := by
    simpa [qf, one_mulVec] using eigen_cross (isHermitian_one : (1 : Matrix n n ℂ).IsHermitian)
      z (P *ᵥ z) 1 (by simp)
  rw [← qf_one, qf_add_vector, qf_one, qf_one, hc, normSq_involution hP hP2, hz] at hp
  rw [← qf_one, qf_add_smul, qf_one, qf_one, hc, normSq_involution hP hP2, hz] at hm
  constructor <;> linarith

omit [DecidableEq n] in
lemma qf_of_eigen (A : Matrix n n ℂ) (z : n → ℂ) (l : ℝ)
    (hz : A *ᵥ z = l • z) : qf A z = l * normSq z := by
  simp [qf, hz, dotProduct_smul, Complex.real_smul, normSq]

/-- The quadratic-form consequence of Eq. (S2a) on Pₐφ, and of (S2b) after changing the sign.
At the top eigenvector this gives κₐ ≥ (x + y)θₐ² − y. -/
lemma residual_nonnegative {A P : Matrix n n ℂ} (hA : A.IsHermitian)
    (hP : P.IsHermitian) (hP2 : P * P = 1) (z : n → ℂ) (l k : ℝ)
    (hz : normSq z = 1) (heig : A *ᵥ z = l • z)
    (hlo : ∀ y, -k * normSq y ≤ qf A y) :
    0 ≤ qf A (P *ᵥ z) + k - (l + k) * (qf P z) ^ 2 := by
  let K := A - (-k) • (1 : Matrix n n ℂ)
  have hK : K.IsHermitian := by simp [K, IsHermitian, conjTranspose_smul, hA.eq]
  have hK0 (y : n → ℂ) : 0 ≤ qf K y := by
    dsimp [K]; rw [qf_shift]; linarith [hlo y]
  have heK : K *ᵥ z = (l + k) • z := by
    simp only [K, sub_mulVec, Matrix.smul_mulVec, one_mulVec, heig, ← sub_smul]
    congr 1
    ring
  have hqK : qf K z = l + k := by rw [qf_of_eigen K z _ heK, hz, mul_one]
  have hcK : cross K z (P *ᵥ z) = (l + k) * qf P z := eigen_cross hK z _ _ heK
  have hpy : qf K (P *ᵥ z) = qf A (P *ᵥ z) + k := by
    dsimp [K]
    rw [qf_shift, normSq_involution hP hP2, hz]
    ring
  have hpos : 0 ≤ l + k := hqK ▸ hK0 z
  have hCS := qf_cauchy K hK0 z (P *ᵥ z)
  rw [hqK, hcK, hpy] at hCS
  by_cases he : l + k = 0
  · have h := hK0 (P *ᵥ z)
    rw [hpy] at h
    simpa [he] using h
  · have hp : 0 < l + k := lt_of_le_of_ne hpos (Ne.symm he)
    have hh : (l + k) * ((l + k) * (qf P z) ^ 2 - (qf A (P *ᵥ z) + k)) ≤ 0 := by
      nlinarith only [hCS]
    have hh' := nonpos_of_mul_nonpos_right hh hp
    linarith

lemma plus_qf (P : Matrix n n ℂ) (z : n → ℂ) :
    qf (plus P) z = (normSq z + qf P z) / 2 := by
  rw [plus, qf_smul, qf_add_matrix, qf_one]
  ring

lemma plus_block_eigen {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (P : Matrix n n ℂ) (hP : P.IsHermitian) (z : n → ℂ) (l : ℝ)
    (hz : normSq z = 1) (heig : A *ᵥ z = l • z) :
    qf (block (plus P) A) z = (l + qf A (P *ᵥ z) + 2 * l * qf P z) / 4 := by
  rw [qf_block (plus_hermitian hP)]
  have hp : plus P *ᵥ z = (1 / 2 : ℝ) • (z + P *ᵥ z) := by
    simp [plus, Matrix.smul_mulVec, add_mulVec]
  rw [hp, qf_smul_vector, qf_add_vector, eigen_cross hA z _ l heig,
    qf_of_eigen A z l heig, hz]
  change (1 / 2 : ℝ) ^ 2 * (l * 1 + 2 * (l * qf P z) + qf A (P *ᵥ z)) = _
  ring

lemma minus_block_eigen {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (P : Matrix n n ℂ) (hP : P.IsHermitian) (z : n → ℂ) (l : ℝ)
    (hz : normSq z = 1) (heig : A *ᵥ z = l • z) :
    qf (block (minus P) A) z = (l + qf A (P *ᵥ z) - 2 * l * qf P z) / 4 := by
  have h := plus_block_eigen hA (-P) hP.neg z l hz heig
  have hneg : qf (-P) z = -qf P z := by simp [qf, neg_mulVec, dotProduct_neg]
  have hv : qf A ((-P) *ᵥ z) = qf A (P *ᵥ z) := by
    simpa [neg_mulVec] using qf_smul_vector A (-1) (P *ᵥ z)
  simpa [minus, hneg, hv, sub_eq_add_neg] using h

end
end StabilizerInradius.Forms
