import StabilizerInradius.Witnesses.PureStates
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

namespace StabilizerInradius
open scoped Matrix

private theorem signedAction {n : ℕ} {R P : Op n} (hR : PureStabilizer R)
    (hP : SignedPauli P) : P * R = R ∨ P * R = -R ∨ R * P * R = 0 := by
  obtain ⟨a, rfl | rfl⟩ := hP
  · exact hR.pauli_action a
  · rcases hR.pauli_action a with h | h | h
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inr (by simp [h]))

private theorem signedHermitian {n : ℕ} {P : Op n} (hP : SignedPauli P) :
    P.IsHermitian := by
  obtain ⟨a, rfl | rfl⟩ := hP
  · exact pauli_hermitian n a
  · exact (pauli_hermitian n a).neg

private theorem signedSquare {n : ℕ} {P : Op n} (hP : SignedPauli P) :
    P * P = 1 := by
  obtain ⟨a, rfl | rfl⟩ := hP <;> simp [pauli_square]

private theorem outcome_hermitian {n : ℕ} {P : Op n} (hP : P.IsHermitian) :
    ((1/2:ℂ) • (1+P)).IsHermitian := by
  change _ᴴ = _
  simp [Matrix.conjTranspose_smul, hP.eq]

private theorem outcome_idem {n : ℕ} {P : Op n} (hP : P*P=1) :
    ((1/2:ℂ) • (1+P)) * ((1/2:ℂ) • (1+P)) = (1/2:ℂ) • (1+P) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h : (1+P)*(1+P)=(2:ℂ) • (1+P) := by
    rw [show (2 : ℂ) = 1+1 by norm_num, add_smul, one_smul]
    noncomm_ring [hP]
  rw [h, smul_smul]
  norm_num

private theorem half_double {n : ℕ} (R : Op n) : (1/2 : ℂ) • (R+R) = R := by
  rw [← two_smul ℂ R, smul_smul]
  norm_num

private theorem outcome_mul_self {n : ℕ} {P : Op n} (hP : P*P=1) :
    ((1/2:ℂ) • (1+P)) * P = (1/2:ℂ) • (1+P) := by
  rw [Matrix.smul_mul, add_mul, one_mul, hP, add_comm P]

private theorem postselect_action {n : ℕ} {R P T : Op n}
    (hR : PureStabilizer R) (hP : SignedPauli P) (hT : SignedPauli T)
    (hpairs : T*P=P*T ∨ T*P= -(P*T))
    (hproduct : T*P=P*T → SignedPauli (P*T)) :
    let Q := (1/2:ℂ) • (1+P)
    let U := (2:ℂ) • (Q*R*Q)
    T * U = U ∨ T * U = -U ∨ U * T * U = 0 := by
  dsimp only
  let Q := (1/2:ℂ) • (1+P)
  let U := (2:ℂ) • (Q*R*Q)
  change T*U=U ∨ T*U= -U ∨ U*T*U=0
  have hQQ : Q*Q=Q := outcome_idem (signedSquare hP)
  have hQP : Q*P=Q := outcome_mul_self (signedSquare hP)
  have sandwich (h : R*(Q*T*Q)*R=0) : U*T*U=0 := by
    dsimp [U]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h' : Q*R*Q*T*(Q*R*Q)=Q*(R*(Q*T*Q)*R)*Q := by noncomm_ring
    rw [h',h]
    simp
  rcases hpairs with hTP | hTP
  · have hTQ : T*Q=Q*T := by
      dsimp [Q]
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, one_mul, mul_one, hTP]
    have eigen (S : Op n) (hS : Q*(T*R) = Q*S) :
        T*U=(2:ℂ) • (Q*S*Q) := by
      dsimp [U]
      rw [Matrix.mul_smul, ← mul_assoc, ← mul_assoc, hTQ, mul_assoc Q T R, hS]
    rcases signedAction hR hT with h | h | h
    · exact Or.inl (eigen R (by rw [h]))
    · right; left; simpa [U] using eigen (-R) (by rw [h])
    · rcases signedAction hR (hproduct hTP) with k | k | k
      · left; apply eigen R
        calc Q*(T*R)=Q*((P*T)*R) := by simp only [← mul_assoc, hQP]
             _=Q*R := by rw [k]
      · right; left
        have e := eigen (-R) (by
          calc Q*(T*R)=Q*((P*T)*R) := by simp only [← mul_assoc, hQP]
               _=Q*(-R) := by rw [k])
        simpa [U] using e
      · right; right; apply sandwich
        have e : Q*T*Q=Q*T := by rw [mul_assoc, hTQ, ← mul_assoc, hQQ]
        rw [e]
        dsimp [Q]
        simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, one_mul, mul_add]
        rw [h,k,add_zero,smul_zero]
  · right; right; apply sandwich
    have hzero : (1+P)*T*(1+P)=0 := by
      calc (1+P)*T*(1+P) = T+P*T + T*P + P*(T*P) := by noncomm_ring
           _ = 0 := by rw [hTP, mul_neg, ← mul_assoc, signedSquare hP, one_mul]; abel
    dsimp [Q]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hzero, smul_zero, mul_zero, zero_mul]

private theorem postselect_general {n : ℕ} {R P : Op n}
    (hR : PureStabilizer R) (hP : SignedPauli P)
    (pairs : ∀ a, pauli n a * P = P * pauli n a ∨ pauli n a * P = -(P * pauli n a))
    (product : ∀ a, pauli n a * P = P * pauli n a → SignedPauli (P * pauli n a)) :
    let Q := (1/2:ℂ) • (1+P)
    Q*R*Q=0 ∨ Q*R*Q=R ∨ (Q*R*Q).trace=1/2 ∧ PureStabilizer ((2:ℂ) • (Q*R*Q)) := by
  let Q := (1/2:ℂ) • (1+P)
  change Q*R*Q=0 ∨ Q*R*Q=R ∨ (Q*R*Q).trace=1/2 ∧ PureStabilizer ((2:ℂ) • (Q*R*Q))
  have hh : Q.IsHermitian := outcome_hermitian (signedHermitian hP)
  have hQQ : Q*Q=Q := outcome_idem (signedSquare hP)
  rcases signedAction hR hP with hfix | hneg | horth
  · right; left
    have hl : Q*R=R := by simpa [Q, add_mul, hfix] using half_double R
    have hr := congrArg Matrix.conjTranspose hl
    rw [hl]
    simpa only [Matrix.conjTranspose_mul, hh.eq, hR.hermitian.eq] using hr
  · left
    have hl : Q*R=0 := by simp [Q, add_mul, hneg]
    rw [hl, zero_mul]
  · right; right
    have hRQR : R*Q*R=(1/2:ℂ) • R := by
      dsimp [Q]
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, mul_one, add_mul, horth,
        hR.idempotent, add_zero]
    have trPR : (P*R).trace = 0 := by
      calc (P*R).trace = (R*P*R).trace := by
             rw [Matrix.trace_mul_cycle, hR.idempotent, Matrix.trace_mul_comm P R]
           _ = 0 := by simp [horth]
    have trQR : (Q*R*Q).trace = 1/2 := by
      rw [Matrix.trace_mul_cycle, hQQ]
      simp [Q, Matrix.trace_smul, add_mul, Matrix.trace_add, trPR, hR.trace_one, smul_eq_mul]
    refine ⟨trQR, ?_⟩
    constructor
    · change _ᴴ = _
      simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hh.eq, hR.hermitian.eq, mul_assoc]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have he : Q*R*Q*(Q*R*Q)= Q*(R*(Q*Q)*R)*Q := by noncomm_ring
      rw [he, hQQ, hRQR, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      norm_num
      dsimp only [Q]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    · simp [Matrix.trace_smul, trQR, smul_eq_mul]
    · intro a
      exact postselect_action hR hP ⟨a, Or.inl rfl⟩ (pairs a) (product a)


private def firstBitString : (n : ℕ) → BasisIndex n
  | 0 => ()
  | n+1 => (0, firstBitString n)

theorem SignedPauli.mul_of_commute {n : ℕ} {P T : Op n}
    (hP : SignedPauli P) (hT : SignedPauli T) (h : T*P=P*T) :
    SignedPauli (P*T) := by
  have he : ∃ (e : ℂ) (a : PauliLabel n), P*T=e • pauli n a := by
    obtain ⟨a, rfl | rfl⟩ := hP <;> obtain ⟨b, rfl | rfl⟩ := hT
    · exact ⟨_,_,pauli_product n a b⟩
    · exact ⟨-productPhase n a b,_, by rw [mul_neg, pauli_product, neg_smul]⟩
    · exact ⟨-productPhase n a b,_, by rw [neg_mul, pauli_product, neg_smul]⟩
    · exact ⟨productPhase n a b,_, by rw [neg_mul_neg, pauli_product]⟩
  obtain ⟨e,a,he⟩ := he
  have hp : (P*T)*(P*T)=1 := by
    calc (P*T)*(P*T) = P*(T*P)*T := by noncomm_ring
         _ = 1 := by rw [h, ← mul_assoc, signedSquare hP, one_mul, signedSquare hT]
  rw [he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli_square] at hp
  have diag := congrArg (fun M : Op n => M (firstBitString n) (firstBitString n)) hp
  have hsq : e^2=1 := by simpa [pow_two, Matrix.smul_apply, smul_eq_mul] using diag
  obtain eq | eq := sq_eq_one_iff.mp hsq
  · exact ⟨a, Or.inl (by simpa [eq] using he)⟩
  · exact ⟨a, Or.inr (by simpa [eq] using he)⟩

/-- A Pauli outcome on a pure stabilizer projector is impossible, certain, or
has probability one half and a pure stabilizer posterior. -/
theorem pauli_postselect {n : ℕ} {R P : Op n} (hR : PureStabilizer R) (hP : SignedPauli P) :
    let Q := (1/2:ℂ) • (1+P)
    Q*R*Q=0 ∨ Q*R*Q=R ∨ (Q*R*Q).trace=1/2 ∧ PureStabilizer ((2:ℂ) • (Q*R*Q)) := by
  apply postselect_general hR hP
  · intro a
    obtain ⟨b, rfl | rfl⟩ := hP
    · exact pauli_commute_or_anticommute n a b
    · rcases pauli_commute_or_anticommute n a b with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (by simp [h])
  · intro a
    exact hP.mul_of_commute ⟨a, Or.inl rfl⟩

/-- Form used for the dual witness cone: every nonzero postselection is a
nonnegative multiple of another stabilizer projector. -/
theorem pauli_postselect_ray {n : ℕ} {R P : Op n} (hR : PureStabilizer R) (hP : SignedPauli P) :
    let Q := (1/2:ℂ) • (1+P)
    Q*R*Q=0 ∨ ∃ (p : ℝ) (U : Op n), 0 ≤ p ∧ PureStabilizer U ∧ Q*R*Q=(p:ℂ) • U := by
  rcases pauli_postselect hR hP with hz | h | ⟨_,hu⟩
  · exact Or.inl hz
  · exact Or.inr ⟨1,R,by norm_num,hR,by simpa using h⟩
  · right
    exact ⟨1/2,_,by norm_num,hu,by simp [smul_smul]⟩

end StabilizerInradius
