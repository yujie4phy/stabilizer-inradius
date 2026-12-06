import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The tensor-product Hermitian Pauli matrices and their two completeness identities. -/

open scoped BigOperators Matrix Kronecker
namespace StabilizerInradius

/-- Binary strings and Pauli strings, with the first qubit as the outer tensor factor. -/
def BasisIndex : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin 2 × BasisIndex n

def PauliLabel : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin 4 × PauliLabel n

instance basisFinite : (n : ℕ) → Fintype (BasisIndex n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => @instFintypeProd _ _ inferInstance (basisFinite n)

instance labelFinite : (n : ℕ) → Fintype (PauliLabel n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => @instFintypeProd _ _ inferInstance (labelFinite n)

instance basisDecEq : (n : ℕ) → DecidableEq (BasisIndex n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => @instDecidableEqProd _ _ inferInstance (basisDecEq n)

instance labelDecEq : (n : ℕ) → DecidableEq (PauliLabel n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => @instDecidableEqProd _ _ inferInstance (labelDecEq n)

abbrev Op (n : ℕ) := Matrix (BasisIndex n) (BasisIndex n) ℂ

def onePauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

noncomputable def pauli : (n : ℕ) → PauliLabel n → Op n
  | 0, _ => 1
  | n + 1, a => onePauli a.1 ⊗ₖ pauli n a.2

@[simp] theorem card_basis (n : ℕ) : Fintype.card (BasisIndex n) = 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change Fintype.card (Fin 2 × BasisIndex n) = _
    simp [ih, pow_succ, Nat.mul_comm]

theorem onePauli_hermitian (a : Fin 4) : (onePauli a).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [onePauli]

theorem onePauli_square (a : Fin 4) : onePauli a * onePauli a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, onePauli, Complex.I_mul_I]

theorem pauli_hermitian (n : ℕ) (a : PauliLabel n) : (pauli n a).IsHermitian := by
  induction n with
  | zero => exact Matrix.isHermitian_one
  | succ n ih =>
    change (onePauli a.1 ⊗ₖ pauli n a.2)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, (onePauli_hermitian a.1).eq, (ih a.2).eq]
    rfl

theorem pauli_square (n : ℕ) (a : PauliLabel n) : pauli n a * pauli n a = 1 := by
  induction n with
  | zero => simp [pauli]
  | succ n ih =>
    change (onePauli a.1 ⊗ₖ pauli n a.2) * (onePauli a.1 ⊗ₖ pauli n a.2) = _
    rw [← Matrix.mul_kronecker_mul, onePauli_square, ih, Matrix.one_kronecker_one]
    rfl

/-- Identity label, including on the zero-qubit tensor unit. -/
def identityLabel : (n : ℕ) → PauliLabel n
  | 0 => ()
  | n + 1 => (0, identityLabel n)

@[simp] theorem pauli_identity (n : ℕ) : pauli n (identityLabel n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change onePauli 0 ⊗ₖ pauli n (identityLabel n) = _
    have h : onePauli 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [onePauli]
    rw [h, ih, Matrix.one_kronecker_one]
    rfl

theorem onePauli_orthogonal (a b : Fin 4) :
    (onePauli a * onePauli b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, onePauli, Complex.I_mul_I]

theorem pauli_orthogonal (n : ℕ) (a b : PauliLabel n) :
    (pauli n a * pauli n b).trace = if a = b then (2:ℂ)^n else 0 := by
  induction n with
  | zero =>
    cases a; cases b
    change (1 * (1:Matrix Unit Unit ℂ)).trace = 1
    simp [Matrix.trace_one, Fintype.card_unique]
  | succ n ih =>
    obtain ⟨a,u⟩ := a
    obtain ⟨b,v⟩ := b
    change ((onePauli a ⊗ₖ pauli n u) * (onePauli b ⊗ₖ pauli n v)).trace =
      if (a,u) = (b,v) then (2:ℂ)^(n+1) else 0
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, onePauli_orthogonal, ih]
    by_cases ha : a = b <;> by_cases hu : u = v <;> simp [ha, hu, pow_succ, mul_comm]

theorem pauli_trace (n : ℕ) (a : PauliLabel n) :
    (pauli n a).trace = if a = identityLabel n then (2:ℂ)^n else 0 := by
  simpa only [pauli_identity, mul_one] using pauli_orthogonal n a (identityLabel n)

private theorem onePauli_complete (i j k l : Fin 2) :
    (∑ a, onePauli a i j * onePauli a k l) = if i = l ∧ j = k then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fin.sum_univ_succ, onePauli, Complex.I_mul_I]

/-- The two entries are paired in reversed order, as in a trace product. -/
theorem pauli_complete (n : ℕ) (i j k l : BasisIndex n) :
    (∑ a, pauli n a i j * pauli n a k l) =
      if i = l ∧ j = k then (2 : ℂ)^n else 0 := by
  induction n with
  | zero =>
    cases i; cases j; cases k; cases l
    change (∑ _a : Unit, (1 : ℂ) * 1) = 1
    rw [Fintype.sum_unique]
    norm_num
  | succ n ih =>
    obtain ⟨i,u⟩ := i
    obtain ⟨j,v⟩ := j
    obtain ⟨k,s⟩ := k
    obtain ⟨l,t⟩ := l
    change (∑ a : Fin 4 × PauliLabel n,
      (onePauli a.1 i j * pauli n a.2 u v) * (onePauli a.1 k l * pauli n a.2 s t)) =
        if (i,u) = (l,t) ∧ (j,v) = (k,s) then (2:ℂ)^(n+1) else 0
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ (b : Fin 4) (c : PauliLabel n),
        (onePauli b i j * pauli n c u v) * (onePauli b k l * pauli n c s t) =
        (onePauli b i j * onePauli b k l) * (pauli n c u v * pauli n c s t) from fun _ _ => by ring,
      ← Finset.mul_sum, ih, ← Finset.sum_mul, onePauli_complete]
    by_cases h : i = l <;> by_cases h' : j = k <;> by_cases hu : u = t <;> by_cases hv : v = s <;>
      simp [h,h',hu,hv, Prod.mk.injEq, pow_succ, mul_comm]

private lemma sum_rotate {α β : Type*} [Fintype α] [Fintype β] (f : α → β → β → ℂ) :
    (∑ a, ∑ i, ∑ j, f a i j) = ∑ i, ∑ j, ∑ a, f a i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Reconstruction of a matrix from its Pauli coefficients, entry by entry. -/
theorem pauli_reconstruct (n : ℕ) (F : Op n) (i j : BasisIndex n) :
    (∑ a, (F * pauli n a).trace * pauli n a i j) = (2:ℂ)^n * F i j := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [sum_rotate]
  calc
    _ = ∑ u, ∑ v, F u v * (∑ a, pauli n a v u * pauli n a i j) := by
      simp_rw [Finset.mul_sum, mul_assoc]
    _ = _ := by
      simp_rw [pauli_complete, mul_ite, mul_zero, ite_and]
      simp [Finset.sum_ite_eq', mul_comm]

/-- Eq. (S1), first identity (eq:paulisums). For d = 2ⁿ,
Σₐ Tr(PₐF)Tr(PₐG) = d Tr(FG). -/
theorem eqS1_pauli_parseval (n : ℕ) (F G : Op n) :
    (∑ a, (pauli n a * F).trace * (pauli n a * G).trace) =
      (2:ℂ)^n * (F * G).trace := by
  classical
  have hf (a : PauliLabel n) := Matrix.trace_mul_comm (pauli n a) F
  simp_rw [hf]
  calc
    _ = ∑ a, ∑ i, ∑ j, (F * pauli n a).trace * pauli n a i j * G j i := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    _ = ∑ i, ∑ j, (∑ a, (F * pauli n a).trace * pauli n a i j) * G j i := by
      rw [sum_rotate]
      simp_rw [Finset.sum_mul]
    _ = _ := by
      simp_rw [pauli_reconstruct]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

/-- Eq. (S1), second identity (eq:paulisums). Σₐ Pₐ F Pₐ = d (Tr F) I. -/
theorem eqS1_pauli_twirl (n : ℕ) (F : Op n) :
    (∑ a, pauli n a * F * pauli n a) = ((2:ℂ)^n * F.trace) • (1 : Op n) := by
  classical
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [sum_rotate]
  calc
    _ = ∑ v, ∑ u, F u v * (∑ a, pauli n a i u * pauli n a v j) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro a _
      ring
    _ = _ := by
      simp_rw [pauli_complete]
      by_cases h : i = j
      · subst j
        simp [Matrix.trace, Matrix.smul_apply, smul_eq_mul,
          mul_ite, Finset.sum_ite_eq', Matrix.diag_apply, Finset.mul_sum, mul_comm]
      · simp [h, Matrix.smul_apply, smul_eq_mul]



private theorem one_signed (a b : Fin 4) :
    onePauli a * onePauli b = onePauli b * onePauli a ∨
    onePauli a * onePauli b = -(onePauli b * onePauli a) := by
  fin_cases a <;> fin_cases b <;> first
    | (left; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [onePauli, Matrix.mul_apply, Fin.sum_univ_succ, Complex.I_mul_I]; done)
    | (right; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [onePauli, Matrix.mul_apply, Fin.sum_univ_succ, Complex.I_mul_I])

theorem pauli_commute_or_anticommute (n : ℕ) (a b : PauliLabel n) :
    pauli n a * pauli n b = pauli n b * pauli n a ∨
    pauli n a * pauli n b = -(pauli n b * pauli n a) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    obtain ⟨a,u⟩ := a
    obtain ⟨b,v⟩ := b
    change (onePauli a ⊗ₖ pauli n u) * (onePauli b ⊗ₖ pauli n v) =
      (onePauli b ⊗ₖ pauli n v) * (onePauli a ⊗ₖ pauli n u) ∨
      (onePauli a ⊗ₖ pauli n u) * (onePauli b ⊗ₖ pauli n v) =
      -((onePauli b ⊗ₖ pauli n v) * (onePauli a ⊗ₖ pauli n u))
    simp only [← Matrix.mul_kronecker_mul]
    rcases one_signed a b with h | h <;> rcases ih u v with g | g
    · exact Or.inl (by rw [h,g])
    · right; rw [h,g]; ext ⟨i,j⟩ ⟨k,l⟩; simp
    · right; rw [h,g]; ext ⟨i,j⟩ ⟨k,l⟩; simp
    · left; rw [h,g]; ext ⟨i,j⟩ ⟨k,l⟩; simp



/-- Multiplication table with scalar phases removed (rows and columns: I,X,Y,Z). -/
def oneProduct : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]]

noncomputable def onePhase : Fin 4 → Fin 4 → ℂ :=
  ![![1,1,1,1], ![1,1,Complex.I,-Complex.I],
    ![1,-Complex.I,1,Complex.I], ![1,Complex.I,-Complex.I,1]]

private theorem one_product (a b : Fin 4) :
    onePauli a * onePauli b = onePhase a b • onePauli (oneProduct a b) := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [onePauli, onePhase, oneProduct, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_succ, Complex.I_mul_I] <;>
    simp only [show (![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]) (2 : Fin 4) = !![0, -Complex.I; Complex.I, 0] by rfl,
      show (![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]) (3 : Fin 4) = !![1, 0; 0, -1] by rfl] <;>
    norm_num [Complex.I_mul_I]

private theorem one_phase_pow (a b : Fin 4) : onePhase a b ^ 4 = 1 := by
  fin_cases a <;> fin_cases b <;> norm_num [onePhase, pow_succ, Complex.I_mul_I]

def productLabel : (n : ℕ) → PauliLabel n → PauliLabel n → PauliLabel n
  | 0, _, _ => ()
  | n + 1, (a,u), (b,v) => (oneProduct a b, productLabel n u v)

noncomputable def productPhase : (n : ℕ) → PauliLabel n → PauliLabel n → ℂ
  | 0, _, _ => 1
  | n + 1, (a,u), (b,v) => onePhase a b * productPhase n u v

theorem productPhase_pow (n : ℕ) (a b : PauliLabel n) : productPhase n a b ^ 4 = 1 := by
  induction n with
  | zero => simp [productPhase]
  | succ n ih =>
    obtain ⟨a,u⟩ := a
    obtain ⟨b,v⟩ := b
    simp [productPhase, mul_pow, ih, one_phase_pow]

theorem pauli_product (n : ℕ) (a b : PauliLabel n) :
    pauli n a * pauli n b = productPhase n a b • pauli n (productLabel n a b) := by
  induction n with
  | zero => simp [pauli, productPhase]
  | succ n ih =>
    obtain ⟨a,u⟩ := a
    obtain ⟨b,v⟩ := b
    change (onePauli a ⊗ₖ pauli n u) * (onePauli b ⊗ₖ pauli n v) = _
    rw [← Matrix.mul_kronecker_mul, one_product, ih, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    rfl

end StabilizerInradius
