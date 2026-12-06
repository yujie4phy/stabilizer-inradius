import StabilizerInradius.Algebra.HermitianForms
import StabilizerInradius.Witnesses.NormalizedBlocks

/-! The Hilbert--Schmidt spread of the two blocks of a Pauli measurement.
Project each extremal eigenvector into the two outcomes. Its distinguished
spectral weight in either projection equals the square of the outcome probability. -/
open scoped Matrix BigOperators
open Matrix StabilizerInradius
namespace StabilizerInradius

open Forms
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

private noncomputable def coordWeight (hA : A.IsHermitian) (z : ι → ℂ) (i : ι) : ℝ :=
  Complex.normSq ((((star hA.eigenvectorUnitary : Matrix.unitaryGroup ι ℂ) :
    Matrix ι ι ℂ) *ᵥ z) i)

private lemma weight_sum (hA : A.IsHermitian) (z : ι → ℂ) :
    ∑ j, coordWeight hA z j = normSq z := by
  unfold coordWeight
  rw [← normSq_eq_sum, normSq_unitary]

private lemma weight_bounds (hA : A.IsHermitian) (z : ι → ℂ) (i : ι) (lo hi : ℝ)
    (hlo : ∀ j, lo ≤ hA.eigenvalues j) (hhi : ∀ j, hA.eigenvalues j ≤ hi) :
    lo * normSq z + (hA.eigenvalues i - lo) * coordWeight hA z i ≤ qf A z ∧
    qf A z ≤ hi * normSq z - (hi - hA.eigenvalues i) * coordWeight hA z i := by
  have h (f : ι → ℝ) (hf : ∀ j, 0 ≤ f j) :
      f i * coordWeight hA z i ≤ ∑ j, f j * coordWeight hA z j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hf j) (Complex.normSq_nonneg _)) (Finset.mem_univ i)
  have hlow := h (fun j => hA.eigenvalues j - lo) (fun j => sub_nonneg.mpr (hlo j))
  have hupp := h (fun j => hi - hA.eigenvalues j) (fun j => sub_nonneg.mpr (hhi j))
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, weight_sum] at hlow hupp
  have hq : qf A z = ∑ j, hA.eigenvalues j * coordWeight hA z j := qf_spectral hA z
  rw [hq]
  constructor <;> linarith only [hlow, hupp]

private lemma projected_weight (hA : A.IsHermitian) (i : ι) {Q : Matrix ι ι ℂ}
    (hQ : Q.IsHermitian) :
    coordWeight hA (Q *ᵥ ⇑(hA.eigenvectorBasis i)) i = (qf Q ⇑(hA.eigenvectorBasis i))^2 := by
  let v := ⇑(hA.eigenvectorBasis i)
  have hc : ((((star hA.eigenvectorUnitary : Matrix.unitaryGroup ι ℂ) :
      Matrix ι ι ℂ) *ᵥ (Q *ᵥ v)) i) = star v ⬝ᵥ (Q *ᵥ v) := by
    rfl
  change Complex.normSq _ = (qf Q v)^2
  rw [hc, qf_complex hQ, Complex.normSq_ofReal, pow_two]

private lemma eigen_abs_le_norm {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (j : ι) :
    |hB.eigenvalues j| ≤ Real.sqrt (purity B) := by
  have h : (hB.eigenvalues j)^2 ≤ ∑ k, (hB.eigenvalues k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (hB.eigenvalues k)) (Finset.mem_univ j)
  have ht : purity B = ∑ k, (hB.eigenvalues k)^2 := by
    simpa [purity, pow_two] using trace_pow_eq_sum hB 2
  rw [ht]
  exact Real.le_sqrt_of_sq_le (by simpa using h)

private lemma projected_qf_bounds (hA : A.IsHermitian) {Q : Matrix ι ι ℂ}
    (hQ : Q.IsHermitian) (hQQ : Q*Q=Q) (v : ι → ℂ) :
    let H := Real.sqrt (purity (Q*A*Q))
    let t := qf Q v
    (-H)*t ≤ qf A (Q *ᵥ v) ∧ qf A (Q *ᵥ v) ≤ H*t := by
  let B := Q*A*Q
  have hB : B.IsHermitian := by
    simp only [B, IsHermitian, conjTranspose_mul, hQ.eq, hA.eq, Matrix.mul_assoc]
  have hb (j : ι) := abs_le.mp (eigen_abs_le_norm hB j)
  have hh := And.intro (le_qf_of_le_eigenvalues hB _ (fun j => (hb j).1) (Q *ᵥ v))
    (qf_le_of_eigenvalues_le hB _ (fun j => (hb j).2) (Q *ᵥ v))
  have he : qf B (Q *ᵥ v) = qf A (Q *ᵥ v) := by
    change qf (Forms.block Q A) _ = _
    rw [qf_block hQ, mulVec_mulVec, hQQ]
  rwa [he, normSq_projection hQ hQQ] at hh

/-- Eqs. (S2a,b) and the projected-eigenvector estimate (S3) (eq:topvec).
In the positive branch the comparison used here is
(x+y)⟨φ|Q|φ⟩ − y ≤ ‖QAQ‖₂. The second branch evaluates on the bottom eigenvector. -/
private lemma outcome_spread_bounds (hA : A.IsHermitian) (i k : ι)
    (hlo : ∀ j, hA.eigenvalues k ≤ hA.eigenvalues j)
    (hhi : ∀ j, hA.eigenvalues j ≤ hA.eigenvalues i)
    (hkn : hA.eigenvalues k ≤ 0) (hip : 0 ≤ hA.eigenvalues i)
    {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) (hQQ : Q*Q=Q) :
    let H := Real.sqrt (purity (Q*A*Q))
    let x := hA.eigenvalues i
    let l := hA.eigenvalues k
    l + (x-l)*qf Q ⇑(hA.eigenvectorBasis i) ≤ H ∧
    -x + (x-l)*qf Q ⇑(hA.eigenvectorBasis k) ≤ H := by
  have work (j : ι) := weight_bounds hA (Q *ᵥ ⇑(hA.eigenvectorBasis j)) j _ _ hlo hhi
  have combine (j : ι) := projected_qf_bounds hA hQ hQQ ⇑(hA.eigenvectorBasis j)
  have nonneg (j : ι) : 0 ≤ qf Q ⇑(hA.eigenvectorBasis j) := by
    rw [← normSq_projection hQ hQQ]
    exact normSq_nonneg _
  constructor
  · have b := (work i).1.trans (combine i).2
    rw [normSq_projection hQ hQQ, projected_weight hA i hQ] at b
    rcases (nonneg i).eq_or_lt with h | h
    · simp [← h, hkn.trans (Real.sqrt_nonneg _)]
    · exact le_of_mul_le_mul_right (by convert b using 1; ring) h
  · have b := (combine k).1.trans (work k).2
    rw [normSq_projection hQ hQQ, projected_weight hA k hQ] at b
    rcases (nonneg k).eq_or_lt with h | h
    · simp [← h, (neg_nonpos.mpr hip).trans (Real.sqrt_nonneg _)]
    · apply le_of_mul_le_mul_right _ h
      nlinarith only [b]

/-- The block estimate used in the proof of Lemma S1. Adding the two outcomes gives
|x − y| ≤ ‖Aₐ⁺‖₂ + ‖Aₐ⁻‖₂, including when an eigenvector has zero outcome probability. -/
theorem block_hs_spread {n : ℕ} {A : Op n} (hA : A.IsHermitian) (i k : BasisIndex n)
    (hlo : ∀ j, hA.eigenvalues k ≤ hA.eigenvalues j)
    (hhi : ∀ j, hA.eigenvalues j ≤ hA.eigenvalues i)
    (hkn : hA.eigenvalues k ≤ 0) (hip : 0 ≤ hA.eigenvalues i) (a : PauliLabel n) :
    |hA.eigenvalues i + hA.eigenvalues k| ≤
      Real.sqrt (purity (sandwich (jointOutcome n a 1) A)) +
      Real.sqrt (purity (sandwich (jointOutcome n a (-1)) A)) := by
  let D := jointOutcome n a 1
  let E := jointOutcome n a (-1)
  have hDE : D + E = 1 := by simp [D,E,jointOutcome]; module
  have hsum (j : BasisIndex n) : qf D ⇑(hA.eigenvectorBasis j) + qf E ⇑(hA.eigenvectorBasis j) = 1 := by
    rw [← qf_add_matrix, hDE, qf_one, normSq_eigenvector]
  change |hA.eigenvalues i + hA.eigenvalues k| ≤ Real.sqrt (purity (D*A*D)) + Real.sqrt (purity (E*A*E))
  set x := hA.eigenvalues i
  set l := hA.eigenvalues k
  have pair (j : BasisIndex n) :
      (x-l)*qf D ⇑(hA.eigenvectorBasis j) + (x-l)*qf E ⇑(hA.eigenvectorBasis j) = x-l := by
    rw [← mul_add, hsum, mul_one]
  have hb (Q : Op n) (hQ : Q.IsHermitian) (h2 : Q*Q=Q) :
      l+(x-l)*qf Q ⇑(hA.eigenvectorBasis i) ≤ Real.sqrt (purity (Q*A*Q)) ∧
      -x+(x-l)*qf Q ⇑(hA.eigenvectorBasis k) ≤ Real.sqrt (purity (Q*A*Q)) :=
    outcome_spread_bounds hA i k hlo hhi hkn hip hQ h2
  have bd := hb D (outcome_hermitian a 1) (outcome_square a (Or.inl rfl : signed 1))
  have be := hb E (outcome_hermitian a (-1)) (outcome_square a (Or.inr rfl : signed (-1)))
  apply abs_le.mpr
  constructor
  · linarith only [bd.2, be.2, pair k]
  · linarith only [bd.1, be.1, pair i]

end StabilizerInradius
