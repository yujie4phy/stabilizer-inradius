import StabilizerInradius.Witnesses.PureStates
import Mathlib.Tactic.FinCases

open scoped Matrix Kronecker
namespace StabilizerInradius

private theorem single_action (a : Fin 4) (i : Fin 2) :
    let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single i i 1
    onePauli a * R = R ∨ onePauli a * R = -R ∨ R * onePauli a * R = 0 := by
  dsimp only
  fin_cases a <;> fin_cases i <;>
    first
    | left; ext j k; fin_cases j <;> fin_cases k <;> norm_num [onePauli, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]; done
    | right; left; ext j k; fin_cases j <;> fin_cases k <;> norm_num [onePauli, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]; done
    | right; right; ext j k; fin_cases j <;> fin_cases k <;> norm_num [onePauli, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]

private lemma neg_left_kron {ι κ : Type*} (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [Matrix.kroneckerMap_apply]

private lemma neg_right_kron {ι κ : Type*} (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    X ⊗ₖ (-Y) = -(X ⊗ₖ Y) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [Matrix.kroneckerMap_apply]

private lemma tensor_action {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P U : Matrix ι ι ℂ) (T V : Matrix κ κ ℂ)
    (h : P*U = U ∨ P*U = -U ∨ U*P*U = 0)
    (h' : T*V = V ∨ T*V = -V ∨ V*T*V = 0) :
    (P ⊗ₖ T) * (U ⊗ₖ V) = U ⊗ₖ V ∨ (P ⊗ₖ T) * (U ⊗ₖ V) = -(U ⊗ₖ V) ∨
    (U ⊗ₖ V) * (P ⊗ₖ T) * (U ⊗ₖ V) = 0 := by
  simp only [← Matrix.mul_kronecker_mul]
  rcases h with h | h | h
  · rcases h' with h' | h' | h'
    · exact Or.inl (by rw [h,h'])
    · exact Or.inr (Or.inl (by rw [h,h',neg_right_kron]))
    · exact Or.inr (Or.inr (by rw [h',Matrix.kronecker_zero]))
  · rcases h' with h' | h' | h'
    · exact Or.inr (Or.inl (by rw [h,h',neg_left_kron]))
    · exact Or.inl (by rw [h,h',neg_left_kron,neg_right_kron,neg_neg])
    · exact Or.inr (Or.inr (by rw [h',Matrix.kronecker_zero]))
  · exact Or.inr (Or.inr (by rw [h,Matrix.zero_kronecker]))

/-- Every computational-basis projector is a test, including in dimension one. -/
theorem computational_pure (n : ℕ) (i : BasisIndex n) :
    PureStabilizer (Matrix.single i i (1 : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.IsHermitian]
  · simp [Matrix.single_mul_single_same]
  · simp
  · intro a
    induction n with
    | zero => exact Or.inl (by simp [pauli])
    | succ n ih =>
      obtain ⟨j,k⟩ := i
      obtain ⟨b,c⟩ := a
      let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single j j 1
      let V : Op n := Matrix.single k k 1
      have hk : U ⊗ₖ V = Matrix.single (j,k) (j,k) 1 := by
        simpa [U, V] using Matrix.single_kronecker_single j j k k (1:ℂ) (1:ℂ)
      have hh := tensor_action (onePauli b) U (pauli n c) V (single_action b j) (ih k c)
      rw [hk] at hh
      exact hh

end StabilizerInradius
