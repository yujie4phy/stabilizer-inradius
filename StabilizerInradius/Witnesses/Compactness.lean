import StabilizerInradius.Witnesses.PauliBasis
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Compactness and attained extrema for trace-one stabilizer witnesses. -/

open scoped BigOperators Matrix
open Set

namespace StabilizerInradius

variable {ι : Type*} [Fintype ι]

/-- Trace-one Hermitian witnesses tested on the projectors in S. -/
def witnessSet (S : Set (Matrix ι ι ℂ)) : Set (Matrix ι ι ℂ) :=
  {A | A.IsHermitian ∧ A.trace = 1 ∧ ∀ Q ∈ S, 0 ≤ (A * Q).trace.re}

def purity (A : Matrix ι ι ℂ) : ℝ := (A * A).trace.re

theorem isClosed_witnessSet (S : Set (Matrix ι ι ℂ)) : IsClosed (witnessSet S) := by
  have hh : IsClosed {A : Matrix ι ι ℂ | A.IsHermitian} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  have ht : IsClosed {A : Matrix ι ι ℂ | A.trace = 1} :=
    isClosed_eq continuous_id.matrix_trace continuous_const
  have he (Q : Matrix ι ι ℂ) : IsClosed {A | 0 ≤ (A * Q).trace.re} :=
    isClosed_le continuous_const
      (Complex.continuous_re.comp (continuous_id.matrix_mul continuous_const).matrix_trace)
  have hall : IsClosed {A : Matrix ι ι ℂ | ∀ Q ∈ S, 0 ≤ (A * Q).trace.re} := by
    simpa only [Set.iInter_ofPred] using (isClosed_biInter (s := S) (fun Q _ => he Q))
  exact hh.inter (ht.inter hall)

/-- For Hermitian A the purity is exactly the sum of the squared entry norms. -/
theorem purity_eq_sum (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    purity A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [purity, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← hA.apply j i, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem isCompact_of_purity_bound {W : Set (Matrix ι ι ℂ)} (hW : IsClosed W)
    (hherm : ∀ A ∈ W, A.IsHermitian) (B : ℝ) (hB : ∀ A ∈ W, purity A ≤ B) :
    IsCompact W := by
  classical
  refine ((isCompact_closedBall (0 : ℂ) (Real.sqrt B)).matrix).of_isClosed_subset hW ?_
  intro A hA i j
  have hj : ‖A i j‖ ^ 2 ≤ ∑ k, ‖A i k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖A i k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have hi : (∑ k, ‖A i k‖ ^ 2) ≤ ∑ l, ∑ k, ‖A l k‖ ^ 2 :=
    Finset.single_le_sum (f := fun l => ∑ k, ‖A l k‖ ^ 2)
      (fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have he := hj.trans (hi.trans ((purity_eq_sum A (hherm A hA)).symm.le.trans (hB A hA)))
  simpa [Metric.mem_closedBall, dist_zero_right] using Real.le_sqrt_of_sq_le he

/-- Parseval and unit-bounded Pauli coordinates give a finite upper bound on the
purity, sufficient for compactness without the sharp bound of Theorem 2. -/
theorem isCompact_of_pauli_coordinates {κ : Type*} [Fintype κ]
    {W : Set (Matrix ι ι ℂ)} (hW : IsClosed W) (hherm : ∀ A ∈ W, A.IsHermitian)
    (d : ℝ) (hd : 0 < d) (c : κ → Matrix ι ι ℂ → ℝ)
    (hparseval : ∀ A ∈ W, d * purity A = ∑ a, (c a A)^2)
    (hcoord : ∀ A ∈ W, ∀ a, |c a A| ≤ 1) : IsCompact W := by
  apply isCompact_of_purity_bound hW hherm ((Fintype.card κ : ℝ) / d)
  intro A hA
  apply (le_div_iff₀ hd).2
  rw [mul_comm, hparseval A hA]
  calc
    _ ≤ ∑ _a : κ, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      have h := (abs_le.mp (hcoord A hA a))
      nlinarith only [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 1 + c a A by linarith only [h.1])]
    _ = _ := by simp

theorem exists_purity_max {W : Set (Matrix ι ι ℂ)} (hc : IsCompact W) (hne : W.Nonempty) :
    ∃ A ∈ W, ∀ B ∈ W, purity B ≤ purity A :=
  hc.exists_isMaxOn hne
    (Complex.continuous_re.comp (continuous_id.matrix_mul continuous_id).matrix_trace).continuousOn

/-- Unit vectors written in computational coordinates. -/
def unitVectors (ι : Type*) [Fintype ι] : Set (ι → ℂ) :=
  {v | ∑ i, ‖v i‖ ^ 2 = (1 : ℝ)}

theorem isCompact_unitVectors : IsCompact (unitVectors ι) := by
  classical
  have closed : IsClosed (unitVectors ι) :=
    isClosed_eq (continuous_finsetSum _ (fun i _ => (continuous_apply i).norm.pow 2))
      continuous_const
  refine (isCompact_pi_infinite (fun _ : ι => isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
    closed ?_
  intro v hv i
  have hi : ‖v i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  change (∑ j, ‖v j‖ ^ 2) = 1 at hv
  change v i ∈ Metric.closedBall (0 : ℂ) 1
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith only [hi, hv, sq_nonneg (‖v i‖ - 1)]

theorem unitVectors_nonempty [Nonempty ι] : (unitVectors ι).Nonempty := by
  classical
  let i : ι := Classical.choice inferInstance
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  change (∑ j : ι, ‖(if j = i then 1 else 0 : ℂ)‖ ^ 2) = 1
  simp [apply_ite]

/-- The real part of ⟨v, A v⟩, expressed in coordinates. -/
def rayleigh (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  ∑ i, ∑ j, (star (v i) * A i j * v j).re

theorem continuous_rayleigh :
    Continuous (fun t : Matrix ι ι ℂ × (ι → ℂ) => rayleigh t.1 t.2) := by
  have cv (i : ι) : Continuous (fun t : Matrix ι ι ℂ × (ι → ℂ) => t.2 i) :=
    (continuous_apply i).comp continuous_snd
  have ca (i j : ι) : Continuous (fun t : Matrix ι ι ℂ × (ι → ℂ) => t.1 i j) :=
    continuous_fst.matrix_elem i j
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact Complex.continuous_re.comp (((continuous_star.comp (cv i)).mul (ca i j)).mul (cv j))

/-- Maximize the Rayleigh quotient jointly over the witnesses and the unit sphere. -/
theorem exists_rayleigh_max [Nonempty ι] {W : Set (Matrix ι ι ℂ)} (hc : IsCompact W)
    (hne : W.Nonempty) : ∃ A ∈ W, ∃ v ∈ unitVectors ι,
      ∀ B ∈ W, ∀ u ∈ unitVectors ι, rayleigh B u ≤ rayleigh A v := by
  let K := W ×ˢ unitVectors ι
  have hk : IsCompact K := hc.prod (isCompact_unitVectors (ι := ι))
  have hn : K.Nonempty := Set.prod_nonempty_iff.mpr ⟨hne, unitVectors_nonempty⟩
  obtain ⟨⟨A, v⟩, hav, h⟩ := hk.exists_isMaxOn hn (continuous_rayleigh (ι := ι)).continuousOn
  rw [isMaxOn_iff] at h
  refine ⟨A, hav.1, v, hav.2, ?_⟩
  intro B hB u hu
  exact h (B, u) ⟨hB, hu⟩

/-- Minimize the same Rayleigh quotient. Its witness can differ from a maximizer. -/
theorem exists_rayleigh_min [Nonempty ι] {W : Set (Matrix ι ι ℂ)} (hc : IsCompact W)
    (hne : W.Nonempty) : ∃ A ∈ W, ∃ v ∈ unitVectors ι,
      ∀ B ∈ W, ∀ u ∈ unitVectors ι, rayleigh A v ≤ rayleigh B u := by
  let K := W ×ˢ unitVectors ι
  have hk : IsCompact K := hc.prod (isCompact_unitVectors (ι := ι))
  have hn : K.Nonempty := Set.prod_nonempty_iff.mpr ⟨hne, unitVectors_nonempty⟩
  obtain ⟨⟨A, v⟩, hav, h⟩ := hk.exists_isMinOn hn (continuous_rayleigh (ι := ι)).continuousOn
  rw [isMinOn_iff] at h
  refine ⟨A, hav.1, v, hav.2, ?_⟩
  intro B hB u hu
  exact h (B, u) ⟨hB, hu⟩

/-- The Hilbert--Schmidt pairing of Hermitian matrices is real. -/
theorem trace_mul_im_zero {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (A * B).trace = (A * B).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hB.eq, hA.eq, Matrix.trace_mul_comm]

/-- The concrete Parseval identity turns the probability bounds for Pauli outcomes
into compactness of the witness set. The radius used here depends on n. -/
theorem isCompact_pauli_witnessSet (n : ℕ) (S : Set (Op n))
    (hcoord : ∀ A ∈ witnessSet S, ∀ a, |(pauli n a * A).trace.re| ≤ 1) :
    IsCompact (witnessSet S) := by
  apply isCompact_of_pauli_coordinates (isClosed_witnessSet S) (fun _ h => h.1)
    ((2:ℝ)^n) (by positivity) (fun a A => (pauli n a * A).trace.re) _ hcoord
  intro A hA
  have h := congrArg Complex.re (eqS1_pauli_parseval n A A)
  have hreal (a : PauliLabel n) := trace_mul_im_zero (pauli_hermitian n a) hA.1
  have hcast : ((2:ℂ)^n) = (((2:ℝ)^n : ℝ) : ℂ) := by norm_cast
  have hs : (∑ a, (pauli n a * A).trace * (pauli n a * A).trace).re =
      ∑ a, (pauli n a * A).trace.re ^ 2 := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Complex.mul_re, hreal, zero_mul, sub_zero, pow_two]
  have hd : ((2:ℂ)^n * (A * A).trace).re = (2:ℝ)^n * purity A := by
    rw [hcast]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, purity]
  exact hd.symm.trans (h.symm.trans hs)

theorem rayleigh_eq_dot (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    rayleigh A v = (dotProduct (star v) (A *ᵥ v)).re := by
  simp only [rayleigh, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum,
    mul_assoc]

/-- Every element of the Hermitian eigenbasis has Euclidean length one in coordinates. -/
theorem eigenvector_mem_unitVectors [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (i : ι) : ⇑(hA.eigenvectorBasis i) ∈ unitVectors ι := by
  change (∑ j, ‖hA.eigenvectorBasis i j‖ ^ 2) = 1
  rw [← EuclideanSpace.norm_sq_eq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]

theorem rayleigh_eigenvector [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    rayleigh A ⇑(hA.eigenvectorBasis i) = hA.eigenvalues i := by
  rw [rayleigh_eq_dot]
  exact (hA.eigenvalues_eq i).symm

/-- The unit eigenpairs over W. The eigenvalue is recorded by the Rayleigh quotient. -/
def unitEigenpairs (W : Set (Matrix ι ι ℂ)) : Set (Matrix ι ι ℂ × (ι → ℂ)) :=
  (W ×ˢ unitVectors ι) ∩ {t | t.1 *ᵥ t.2 = rayleigh t.1 t.2 • t.2}

theorem isCompact_unitEigenpairs {W : Set (Matrix ι ι ℂ)} (hc : IsCompact W) :
    IsCompact (unitEigenpairs W) := by
  apply (hc.prod (isCompact_unitVectors (ι := ι))).inter_right
  apply isClosed_eq
  · exact continuous_fst.matrix_mulVec continuous_snd
  · exact (continuous_rayleigh (ι := ι)).smul continuous_snd

/-- The normalized eigenvector for each eigenvalue in the spectral decomposition
belongs to the set over which spectral extrema are taken. -/
theorem eigenvector_mem_unitEigenpairs [DecidableEq ι] {W : Set (Matrix ι ι ℂ)}
    {A : Matrix ι ι ℂ} (ha : A ∈ W) (hA : A.IsHermitian) (i : ι) :
    (A, ⇑(hA.eigenvectorBasis i)) ∈ unitEigenpairs W := by
  refine ⟨⟨ha, eigenvector_mem_unitVectors hA i⟩, ?_⟩
  change A *ᵥ ⇑(hA.eigenvectorBasis i) = rayleigh A ⇑(hA.eigenvectorBasis i) • _
  rw [rayleigh_eigenvector, hA.mulVec_eigenvectorBasis]

theorem unitEigenpairs_nonempty [Nonempty ι] {W : Set (Matrix ι ι ℂ)} (hne : W.Nonempty)
    (hherm : ∀ A ∈ W, A.IsHermitian) : (unitEigenpairs W).Nonempty := by
  classical
  obtain ⟨A, ha⟩ := hne
  let i : ι := Classical.choice inferInstance
  have hA := hherm A ha
  exact ⟨_, eigenvector_mem_unitEigenpairs ha hA i⟩

/-- A compact nonempty family of Hermitian matrices attains its largest and smallest
eigenvalues, allowing the extremizing matrices to differ. -/
theorem exists_spectral_extrema [Nonempty ι] {W : Set (Matrix ι ι ℂ)} (hc : IsCompact W)
    (hne : W.Nonempty) (hherm : ∀ A ∈ W, A.IsHermitian) :
    ∃ lo ∈ unitEigenpairs W, ∃ hi ∈ unitEigenpairs W, ∀ t ∈ unitEigenpairs W,
      rayleigh lo.1 lo.2 ≤ rayleigh t.1 t.2 ∧ rayleigh t.1 t.2 ≤ rayleigh hi.1 hi.2 := by
  have hk := isCompact_unitEigenpairs hc
  have hn := unitEigenpairs_nonempty hne hherm
  obtain ⟨hi, hhi, hmax⟩ := hk.exists_isMaxOn hn (continuous_rayleigh (ι := ι)).continuousOn
  obtain ⟨lo, hlo, hmin⟩ := hk.exists_isMinOn hn (continuous_rayleigh (ι := ι)).continuousOn
  exact ⟨lo, hlo, hi, hhi, fun t ht => ⟨isMinOn_iff.mp hmin t ht, isMaxOn_iff.mp hmax t ht⟩⟩

end StabilizerInradius
