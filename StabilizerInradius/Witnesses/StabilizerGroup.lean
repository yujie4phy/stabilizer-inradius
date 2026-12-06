import StabilizerInradius.Witnesses.PureStates
import StabilizerInradius.Witnesses.Compactness

/-! Equivalence of the ray-action and signed stabilizer cardinality definitions. -/

open scoped BigOperators Matrix

namespace StabilizerInradius

/-- The Pauli labels having a definite sign on the support of the projector. -/
noncomputable def stabilizingLabels {n : ℕ} (R : Op n) : Finset (PauliLabel n) := by
  classical
  exact Finset.univ.filter fun a => pauli n a * R = R ∨ pauli n a * R = -R

@[simp] theorem mem_stabilizingLabels {n : ℕ} (R : Op n) (a : PauliLabel n) :
    a ∈ stabilizingLabels R ↔ pauli n a * R = R ∨ pauli n a * R = -R := by
  classical
  simp [stabilizingLabels]

theorem stabilizing_sign_unique {n : ℕ} {R : Op n} (ht : R.trace = 1) (a : PauliLabel n) :
    ¬(pauli n a * R = R ∧ pauli n a * R = -R) := by
  rintro ⟨hp, hm⟩
  have h := congrArg Matrix.trace (hp.symm.trans hm)
  norm_num [ht] at h

/-- The Paulis giving deterministic outcomes on a nonzero projector commute. -/
theorem stabilizingLabels_commute {n : ℕ} {R : Op n} (ht : R.trace = 1)
    {a b : PauliLabel n} (ha : a ∈ stabilizingLabels R) (hb : b ∈ stabilizingLabels R) :
    pauli n a * pauli n b = pauli n b * pauli n a := by
  rcases pauli_commute_or_anticommute n a b with h | h
  · exact h
  · exfalso
    have hf := congrArg (fun T : Op n => T * R) h
    rcases (mem_stabilizingLabels R a).mp ha with ha | ha <;>
      rcases (mem_stabilizingLabels R b).mp hb with hb | hb <;>
      simp only [neg_mul, mul_assoc, ha, hb, mul_neg, neg_neg] at hf <;>
      have hh := congrArg Matrix.trace hf <;> norm_num [ht] at hh

private theorem compressed_hermitian {n : ℕ} {R P : Op n}
    (hR : R.IsHermitian) (hP : P.IsHermitian) : (R * P * R).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, hR.eq, hP.eq, mul_assoc]

private theorem compress_purity_sum {n : ℕ} {R : Op n} (hR : R * R = R) (ht : R.trace = 1) :
    (∑ a, purity (R * pauli n a * R)) = (2 : ℝ) ^ n := by
  have hcomp (P : Op n) : ((R*P*R) * (R*P*R)).trace = (P*R*P*R).trace := by
    calc
      _ = (R * (P * R * P * R)).trace := by
        have hh : (R*P*R) * (R*P*R) = R * (P * ((R*R) * (P*R))) := by simp only [mul_assoc]
        rw [hh, hR]
        simp only [mul_assoc]
      _ = ((P*R*P*R) * R).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [mul_assoc (P*R*P) R R, hR]
  simp only [purity, hcomp]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, eqS1_pauli_twirl, ht, mul_one,
    smul_mul_assoc, one_mul, Matrix.trace_smul, ht]
  simp only [smul_eq_mul, mul_one]
  rw [show (2 : ℂ)^n = (((2 : ℝ)^n : ℝ) : ℂ) by norm_cast, Complex.ofReal_re]

private theorem purity_nonneg {n : ℕ} {A : Op n} (ha : A.IsHermitian) : 0 ≤ purity A := by
  rw [purity_eq_sum A ha]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

private theorem eq_zero_of_purity_zero {n : ℕ} {A : Op n}
    (ha : A.IsHermitian) (hz : purity A = 0) : A = 0 := by
  rw [purity_eq_sum A ha] at hz
  have hrow (i : BasisIndex n) : (∑ j, ‖A i j‖ ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))).mp
      hz i (Finset.mem_univ i)
  ext i j
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (‖A i j‖))).mp (hrow i)
    j (Finset.mem_univ j)
  simpa using h

private theorem compress_purity_one {n : ℕ} {R : Op n} (hR : R * R = R) (ht : R.trace = 1)
    {a : PauliLabel n} (ha : a ∈ stabilizingLabels R) : purity (R * pauli n a * R) = 1 := by
  rcases (mem_stabilizingLabels R a).mp ha with hp | hp
  · rw [mul_assoc, hp, hR]
    simp [purity, hR, ht]
  · rw [mul_assoc, hp, mul_neg, hR]
    simp [purity, hR, ht]

/-- A pure projector obeys the Pauli ray-action condition exactly when it is
stabilized by 2^n signed Paulis. Trace one rules out both signs on the same label. -/
theorem pureStabilizer_iff_card {n : ℕ} {R : Op n} (hR : R.IsHermitian)
    (hi : R * R = R) (ht : R.trace = 1) :
    PureStabilizer R ↔ (stabilizingLabels R).card = 2 ^ n := by
  classical
  have hs := compress_purity_sum hi ht
  let L := stabilizingLabels R
  have hind : (∑ a : PauliLabel n, if a ∈ L then (1 : ℝ) else 0) = (L.card : ℝ) := by simp
  have hpos (a : PauliLabel n) := purity_nonneg (compressed_hermitian hR (pauli_hermitian n a))
  constructor
  · intro h
    have hval (a : PauliLabel n) : purity (R * pauli n a * R) = if a ∈ L then 1 else 0 := by
      by_cases ha : a ∈ L
      · simpa only [if_pos ha] using compress_purity_one hi ht ha
      · rw [if_neg ha]
        rcases h.pauli_action a with hp | hp | hp
        · exact (ha ((mem_stabilizingLabels ..).mpr (Or.inl hp))).elim
        · exact (ha ((mem_stabilizingLabels ..).mpr (Or.inr hp))).elim
        · simp [hp, purity]
    simp only [hval, hind] at hs
    exact_mod_cast hs
  · intro hcard
    have hind' : (∑ a : PauliLabel n, if a ∈ L then (1 : ℝ) else 0) = (2 : ℝ) ^ n := by
      rw [hind]; exact_mod_cast hcard
    have hsum : (∑ a : PauliLabel n,
        (purity (R * pauli n a * R) - if a ∈ L then 1 else 0)) = 0 := by
      rw [Finset.sum_sub_distrib, hs, hind', sub_self]
    have hnonneg (a : PauliLabel n) :
        0 ≤ purity (R * pauli n a * R) - if a ∈ L then 1 else 0 := by
      by_cases ha : a ∈ L
      · rw [if_pos ha, compress_purity_one hi ht ha, sub_self]
      · simpa [if_neg ha] using hpos a
    refine ⟨hR, hi, ht, fun a => ?_⟩
    by_cases ha : a ∈ L
    · exact ((mem_stabilizingLabels R a).mp ha).imp_right Or.inl
    · right; right
      apply eq_zero_of_purity_zero (compressed_hermitian hR (pauli_hermitian n a))
      simpa [if_neg ha] using
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hnonneg a)).mp hsum a (Finset.mem_univ a)

/-- Signed Pauli labels whose signed operator fixes the projector. -/
noncomputable def signedFixingLabels {n : ℕ} (R : Op n) : Finset (PauliLabel n × Bool) := by
  classical
  exact Finset.univ.filter fun t => pauli n t.1 * R = if t.2 then R else -R

@[simp] theorem mem_signedFixingLabels {n : ℕ} (R : Op n) (a : PauliLabel n) (b : Bool) :
    (a,b) ∈ signedFixingLabels R ↔ pauli n a * R = if b then R else -R := by
  classical
  simp [signedFixingLabels]

/-- Dropping the sign preserves the count because each stabilizing label has a unique sign. -/
theorem card_signedFixingLabels {n : ℕ} {R : Op n} (ht : R.trace = 1) :
    (signedFixingLabels R).card = (stabilizingLabels R).card := by
  classical
  apply Finset.card_bij (fun x _ => x.1)
  · rintro ⟨a,b⟩ hab
    apply (mem_stabilizingLabels R a).mpr
    cases b
    · exact Or.inr ((mem_signedFixingLabels R a false).mp hab)
    · exact Or.inl ((mem_signedFixingLabels R a true).mp hab)
  · rintro ⟨a,b⟩ hab ⟨c,e⟩ hce heq
    change a = c at heq
    subst c
    cases b <;> cases e
    · rfl
    · exact (stabilizing_sign_unique ht a
        ⟨(mem_signedFixingLabels R a true).mp hce, (mem_signedFixingLabels R a false).mp hab⟩).elim
    · exact (stabilizing_sign_unique ht a
        ⟨(mem_signedFixingLabels R a true).mp hab, (mem_signedFixingLabels R a false).mp hce⟩).elim
    · rfl
  · intro a ha
    rcases (mem_stabilizingLabels R a).mp ha with hp | hm
    · exact ⟨(a,true), (mem_signedFixingLabels R a true).mpr hp, rfl⟩
    · exact ⟨(a,false), (mem_signedFixingLabels R a false).mpr hm, rfl⟩

/-- A pure projector represents a stabilizer state exactly when 2ⁿ signed Pauli
operators fix it. This identifies the preparations tested in Definition 2. -/
theorem pureStabilizer_iff_card_signed {n : ℕ} {R : Op n} (hR : R.IsHermitian)
    (hi : R * R = R) (ht : R.trace = 1) :
    PureStabilizer R ↔ (signedFixingLabels R).card = 2 ^ n := by
  rw [card_signedFixingLabels ht, pureStabilizer_iff_card hR hi ht]

end StabilizerInradius
