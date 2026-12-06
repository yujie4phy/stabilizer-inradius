import StabilizerInradius.Witnesses.ReferenceWitness
import StabilizerInradius.Definitions
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Spectrum of A_F in Eq. (9) (eq:AF). Its characteristic polynomial is
(X − x⋆)(X + y⋆) X^(d−2) on a register of dimension d. -/

open scoped Matrix Kronecker BigOperators
open Polynomial
namespace StabilizerInradius

private lemma charpoly_blocks {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : κ → Matrix ι ι ℂ) :
    (Matrix.blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
  have h : (Matrix.blockDiagonal M).charmatrix = Matrix.blockDiagonal (fun k => (M k).charmatrix) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    by_cases hkl : k = l
    · subst l
      simp [Matrix.charmatrix_apply, Matrix.diagonal_apply]
    · simp [Matrix.blockDiagonal_apply', hkl]
  simpa only [Matrix.charpoly, h] using Matrix.det_blockDiagonal (fun k => (M k).charmatrix)

private lemma referenceQubit_charpoly :
    referenceQubit.charpoly =
      (X - C (StabilizerInradius.xStar : ℂ)) * (X + C (StabilizerInradius.yStar : ℂ)) := by
  have hd : referenceQubit.det = -(1/2 : ℂ) := by
    simp [referenceQubit, Matrix.det_fin_two]
    ring_nf
    norm_num [Complex.I_sq]
  have hsum : (StabilizerInradius.yStar : ℂ) - StabilizerInradius.xStar = -1 := by
    unfold StabilizerInradius.yStar StabilizerInradius.xStar
    push_cast
    ring
  have hprod : (StabilizerInradius.xStar : ℂ) * StabilizerInradius.yStar = 1/2 := by
    have h : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    have hp : StabilizerInradius.xStar * StabilizerInradius.yStar = (1/2 : ℝ) := by
      unfold StabilizerInradius.xStar StabilizerInradius.yStar
      nlinarith only [h]
    simpa using congrArg Complex.ofReal hp
  rw [Matrix.charpoly_fin_two, referenceQubit_trace, hd]
  have hs := congrArg (C : ℂ →+* ℂ[X]) hsum
  have hp := congrArg (C : ℂ →+* ℂ[X]) hprod
  simp only [map_sub, map_neg, map_one, map_mul] at hs hp ⊢
  linear_combination -X * hs + hp

/-- With n ancillas the other 2(2ⁿ−1) eigenvalues are zero, with multiplicity. -/
theorem referenceWitness_charpoly (n : ℕ) :
    (referenceWitness n).charpoly =
      ((X - C (StabilizerInradius.xStar : ℂ)) * (X + C (StabilizerInradius.yStar : ℂ))) *
      X ^ (2 * (2 ^ n - 1)) := by
  classical
  let m := zeroString n
  let blocks (k : BasisIndex n) : Matrix (Fin 2) (Fin 2) ℂ := if k = m then referenceQubit else 0
  have heq : referenceWitness n = Matrix.blockDiagonal blocks := by
    ext ⟨i,k⟩ ⟨j,l⟩
    change (referenceQubit i j * (Matrix.single m m (1 : ℂ)) k l) = _
    by_cases hk : k = m <;> by_cases hl : l = m <;> by_cases hkl : k = l <;>
      simp_all [Matrix.blockDiagonal_apply', blocks, eq_comm]
  rw [heq]
  change (Matrix.charpoly (n := Fin 2 × BasisIndex n) (Matrix.blockDiagonal blocks)) = _
  rw [charpoly_blocks blocks, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
  have hh : (blocks m).charpoly = referenceQubit.charpoly := by simp [blocks]
  rw [hh, referenceQubit_charpoly]
  congr 1
  calc
    _ = ∏ _k ∈ Finset.univ.erase m, (X : ℂ[X]) ^ 2 := by
      apply Finset.prod_congr rfl
      intro k hk
      simp [blocks, (Finset.mem_erase.mp hk).1, Matrix.charpoly_zero]
    _ = _ := by simp [← pow_mul, Finset.card_erase_of_mem]

end StabilizerInradius
