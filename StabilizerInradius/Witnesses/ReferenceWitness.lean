import StabilizerInradius.Witnesses.PureStates
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Matrix.Basis

/-! The explicit purity-two witness and its values on postselected stabilizer tests. -/

open scoped BigOperators Matrix Kronecker ComplexOrder

namespace StabilizerInradius

/-- The top-left two-by-two factor of the manuscript's witness. -/
noncomputable def referenceQubit : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, (1 - Complex.I)/2; (1 + Complex.I)/2, 0]

theorem referenceQubit_hermitian : referenceQubit.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [referenceQubit, Matrix.conjTranspose_apply, sub_eq_add_neg]

theorem referenceQubit_trace : referenceQubit.trace = 1 := by
  norm_num [referenceQubit, Matrix.trace, Fin.sum_univ_succ]

theorem referenceQubit_purity : (referenceQubit * referenceQubit).trace = 2 := by
  norm_num [referenceQubit, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  ring_nf
  norm_num [Complex.I_sq]

/-- The six pure one-qubit stabilizer projectors, with true selecting the + outcome. -/
noncomputable def oneQubitOutcome (axis : Fin 3) (positive : Bool) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℂ) • (1 + (if positive then (1 : ℂ) else -1) • onePauli axis.succ)

theorem referenceQubit_outcome (axis : Fin 3) (positive : Bool) :
    (referenceQubit * oneQubitOutcome axis positive).trace =
      if positive then 1 else 0 := by
  have haxis (a : Fin 3) : onePauli a.succ =
      ![!![0,1;1,0], !![0,-Complex.I;Complex.I,0], !![1,0;0,-1]] a := by
    fin_cases a <;> rfl
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, oneQubitOutcome,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Fin.sum_univ_two]
  simp only [haxis]
  fin_cases axis <;> cases positive <;>
    norm_num [referenceQubit, Matrix.one_apply, Matrix.cons_val, Complex.I_mul_I] <;>
    ring_nf <;> norm_num [Complex.I_sq]

def zeroString : (n : ℕ) → BasisIndex n
  | 0 => ()
  | n+1 => (0, zeroString n)

/-- A_F on n+1 qubits; m selects the computational ancilla outcome. -/
noncomputable def referenceAt (n : ℕ) (m : BasisIndex n) : Op (n+1) :=
  referenceQubit ⊗ₖ Matrix.single m m 1

/-- Eq. (9) (eq:AF). A_F = (I + X + Y + Z)/2 ⊗ (|0⟩⟨0|)^⊗n on n+1 qubits. -/
noncomputable def referenceWitness (n : ℕ) : Op (n+1) :=
  referenceAt n (zeroString n)

theorem referenceAt_hermitian (n : ℕ) (m : BasisIndex n) :
    (referenceAt n m).IsHermitian := by
  change (_ ⊗ₖ _)ᴴ = _
  simp [Matrix.conjTranspose_kronecker, referenceQubit_hermitian.eq, referenceAt]

theorem referenceAt_trace (n : ℕ) (m : BasisIndex n) :
    (referenceAt n m).trace = 1 := by
  change (referenceQubit ⊗ₖ Matrix.single m m (1 : ℂ)).trace = 1
  rw [Matrix.trace_kronecker, referenceQubit_trace, Matrix.trace_single_eq_same, one_mul]

theorem referenceAt_purity (n : ℕ) (m : BasisIndex n) :
    (referenceAt n m * referenceAt n m).trace = 2 := by
  change ((referenceQubit ⊗ₖ Matrix.single m m (1 : ℂ)) *
      (referenceQubit ⊗ₖ Matrix.single m m (1 : ℂ))).trace = 2
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, referenceQubit_purity]
  simp [Matrix.single_mul_single_same]

/-- Conditioning the ancillas on m extracts the corresponding two-by-two block. -/
def ancillaBlock {n : ℕ} (Q : Op (n+1)) (m : BasisIndex n) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => Q (i,m) (j,m)

private noncomputable def paddedAxis {n : ℕ} (m : BasisIndex n) (D : Matrix (Fin 2) (Fin 2) ℂ) :
    Op (n+1) := D ⊗ₖ Matrix.single m m 1

private theorem axis_pairing {n : ℕ} (m : BasisIndex n) (D : Matrix (Fin 2) (Fin 2) ℂ)
    (R : Op (n+1)) : (D * ancillaBlock R m).trace = ((paddedAxis m D) * R).trace := by
  classical
  symm
  change (∑ i : Fin 2 × BasisIndex n, ∑ j : Fin 2 × BasisIndex n,
    (D i.1 j.1 * (Matrix.single m m (1 : ℂ)) i.2 j.2) * R j i) = _
  simp [Fintype.sum_prod_type, Matrix.single_apply, ite_and, mul_ite, ite_mul,
    Matrix.trace, Matrix.mul_apply, ancillaBlock]

theorem referenceAt_pairing {n : ℕ} (m : BasisIndex n) (Q : Op (n+1)) :
    (referenceAt n m * Q).trace = (referenceQubit * ancillaBlock Q m).trace :=
  (axis_pairing m referenceQubit Q).symm

theorem referenceAt_nonneg_of_postselection {n : ℕ} (m : BasisIndex n) (Q : Op (n+1))
    (hQ : ∃ (axis : Fin 3) (positive : Bool) (p : ℝ), 0 ≤ p ∧
      ancillaBlock Q m = (p : ℂ) • oneQubitOutcome axis positive) :
    0 ≤ (referenceAt n m * Q).trace.re := by
  obtain ⟨axis, positive, p, hp, h⟩ := hQ
  rw [referenceAt_pairing, h, Matrix.mul_smul, Matrix.trace_smul, referenceQubit_outcome]
  cases positive <;> simp [hp]

/-- Parseval detects a Pauli with the chosen logical axis and nonzero diagonal ancilla entry. -/
private theorem axis_supported {n : ℕ} (m : BasisIndex n) (a : Fin 4) (R : Op (n+1))
    (h : (onePauli a * ancillaBlock R m).trace ≠ 0) :
    ∃ b : PauliLabel n, pauli n b m m ≠ 0 ∧ (pauli (n+1) (a,b) * R).trace ≠ 0 := by
  classical
  by_contra! hn
  rw [axis_pairing] at h
  have he := eqS1_pauli_parseval (n+1) (paddedAxis m (onePauli a)) R
  have hsum : ∀ b : PauliLabel (n+1),
      (pauli (n+1) b * (paddedAxis m (onePauli a))).trace *
      (pauli (n+1) b * R).trace = 0 := by
    intro ⟨c,b⟩
    have ho := onePauli_orthogonal c a
    change (((onePauli c ⊗ₖ pauli n b) * (onePauli a ⊗ₖ Matrix.single m m (1 : ℂ))).trace * _) = _
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, ho, Matrix.trace_mul_single]
    by_cases hca : c = a
    · subst c
      by_cases hb : pauli n b m m = 0
      · simp [hb]
      · simp [hn b hb]
    · simp [hca]
  simp only [hsum, Finset.sum_const_zero] at he
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) h) he.symm

/-- Two Pauli words with nonzero diagonal entries at the same basis state commute. -/
private theorem diagonally_supported_commute {n : ℕ} (m : BasisIndex n) (a b : PauliLabel n)
    (ha : pauli n a m m ≠ 0) (hb : pauli n b m m ≠ 0) :
    pauli n a * pauli n b = pauli n b * pauli n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨k,t⟩ := m
    obtain ⟨u,a⟩ := a
    obtain ⟨v,b⟩ := b
    change onePauli u k k * pauli n a t t ≠ 0 at ha
    change onePauli v k k * pauli n b t t ≠ 0 at hb
    have hu := (mul_ne_zero_iff.mp ha).1
    have hv := (mul_ne_zero_iff.mp hb).1
    have hlocal : onePauli u * onePauli v = onePauli v * onePauli u := by
      have hd (j : Fin 4) (h : onePauli j k k ≠ 0) : j = 0 ∨ j = 3 := by
        fin_cases k <;> fin_cases j <;> simp_all [onePauli, Matrix.cons_val]
      rcases hd u hu with rfl | rfl <;> rcases hd v hv with rfl | rfl <;> first | rfl |
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [onePauli, Matrix.mul_apply, Fin.sum_univ_succ]
    change (onePauli u ⊗ₖ pauli n a) * (onePauli v ⊗ₖ pauli n b) =
      (onePauli v ⊗ₖ pauli n b) * (onePauli u ⊗ₖ pauli n a)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hlocal,
      ih t a b (mul_ne_zero_iff.mp ha).2 (mul_ne_zero_iff.mp hb).2]

private theorem det_action {n : ℕ} {R : Op n} (hR : PureStabilizer R) (a : PauliLabel n)
    (h : (pauli n a * R).trace ≠ 0) : pauli n a * R = R ∨ pauli n a * R = -R := by
  rcases hR.pauli_action a with ht | ht | hz
  · exact Or.inl ht
  · exact Or.inr ht
  · exfalso
    apply h
    rw [Matrix.trace_mul_comm]
    have he := congrArg Matrix.trace hz
    simpa only [Matrix.trace_mul_cycle, hR.idempotent, Matrix.trace_zero] using he

/-- Distinct logical axes cannot both survive the same computational postselection. -/
private theorem axis_disjoint {n : ℕ} {R : Op (n+1)} (hR : PureStabilizer R)
    (m : BasisIndex n) (a b : Fin 4)
    (hab : onePauli a * onePauli b = -(onePauli b * onePauli a)) :
    (onePauli a * ancillaBlock R m).trace = 0 ∨ (onePauli b * ancillaBlock R m).trace = 0 := by
  by_contra! hn
  obtain ⟨u,hu,htu⟩ := axis_supported m a R hn.1
  obtain ⟨v,hv,htv⟩ := axis_supported m b R hn.2
  have hanti : pauli (n+1) (a,u) * pauli (n+1) (b,v) =
      -(pauli (n+1) (b,v) * pauli (n+1) (a,u)) := by
    change (onePauli a ⊗ₖ pauli n u) * (onePauli b ⊗ₖ pauli n v) =
      -((onePauli b ⊗ₖ pauli n v) * (onePauli a ⊗ₖ pauli n u))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hab, diagonally_supported_commute m u v hu hv]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp
  have hbad := congrArg (fun B : Op (n+1) => (B * R).trace) hanti
  simp only [neg_mul, Matrix.trace_neg, Matrix.mul_assoc] at hbad
  rcases det_action hR (a,u) htu with h1 | h1 <;>
    rcases det_action hR (b,v) htv with h2 | h2 <;>
    norm_num [h1,h2,hR.trace_one] at hbad


/-- Positivity of the compressed density matrix makes every single-axis response nonnegative. -/
private theorem axis_response_nonneg (D : Matrix (Fin 2) (Fin 2) ℂ) (hD : D.PosSemidef)
    (a : Fin 4) : 0 ≤ D.trace.re + (onePauli a * D).trace.re := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := 1 + onePauli a
  have hS : S.IsHermitian := Matrix.isHermitian_one.add (onePauli_hermitian a)
  have hsq : S * S = (1 + onePauli a) + (1 + onePauli a) := by
    dsimp [S]
    rw [add_mul, one_mul, mul_add, mul_one, onePauli_square]
    abel
  have h := Complex.nonneg_iff.mp (hD.mul_mul_conjTranspose_same S).trace_nonneg
  rw [hS.eq, Matrix.trace_mul_cycle, hsq] at h
  simp only [add_mul, one_mul, Matrix.trace_add, Complex.add_re] at h
  linarith [h.1]

/-- The manuscript's A_F is nonnegative on every stabilizer projector. -/
theorem referenceAt_stabilizer_nonneg {n : ℕ} (m : BasisIndex n) {R : Op (n+1)}
    (hR : PureStabilizer R) : 0 ≤ (referenceAt n m * R).trace.re := by
  have hpos : R.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self R
    rwa [hR.hermitian.eq, hR.idempotent] at h
  have hD : (ancillaBlock R m).PosSemidef := hpos.submatrix (fun i => (i,m))
  have h2 := axis_response_nonneg _ hD 2
  have h3 := axis_response_nonneg _ hD 3
  have h1 := axis_response_nonneg _ hD 1
  have anti {a b : Fin 4} (hab : onePauli a * onePauli b = -(onePauli b * onePauli a)) :=
    axis_disjoint hR m a b hab
  have hx : onePauli 1 = !![0,1;1,0] := rfl
  have hy : onePauli 2 = !![0,-Complex.I;Complex.I,0] := rfl
  have hz : onePauli 3 = !![1,0;0,-1] := rfl
  have h12 := @anti 1 2 (by simp only [hx,hy]; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Complex.I_mul_I])
  have h13 := @anti 1 3 (by simp only [hx,hz]; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Complex.I_mul_I])
  have h23 := @anti 2 3 (by simp only [hy,hz]; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Complex.I_mul_I])
  have hseed : referenceQubit + referenceQubit = 1 + onePauli 1 + onePauli 2 + onePauli 3 := by
    rw [hx,hy,hz]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [referenceQubit, Matrix.one_apply, Matrix.cons_val] 
    all_goals ring
  have he := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => (B * ancillaBlock R m).trace.re) hseed
  simp only [add_mul, one_mul, Matrix.trace_add, Complex.add_re] at he
  rw [referenceAt_pairing]
  rcases h12 with h | h <;> rcases h13 with k | k <;> rcases h23 with t | t <;>
    simp only [h,k,t,Complex.zero_re] at he h1 h2 h3 <;> linarith

end StabilizerInradius
