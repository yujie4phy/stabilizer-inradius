import StabilizerInradius

/-! Check the public paper statements, including the maximum with its witness
conditions expanded. Run with `lake env lean Check.lean` after `lake build`. -/
namespace StabilizerInradius.Check

/-- The maximum with the pure-state tests expressed by their signed Pauli stabilizers. -/
theorem maximum_with_explicit_tests (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest ((fun A : Op n => (A * A).trace.re) ''
      {A : Op n | A.IsHermitian ∧ A.trace = 1 ∧
        ∀ R : Op n, R.IsHermitian → R * R = R → R.trace = 1 →
          (signedFixingLabels R).card = 2 ^ n → 0 ≤ (A * R).trace.re}) 2 := by
  have hW : W n = {A : Op n | A.IsHermitian ∧ A.trace = 1 ∧
      ∀ R : Op n, R.IsHermitian → R * R = R → R.trace = 1 →
        (signedFixingLabels R).card = 2 ^ n → 0 ≤ (A * R).trace.re} := by
    ext A
    constructor
    · intro hA
      refine ⟨hA.1, hA.2.1, ?_⟩
      intro R hH hI hT hcount
      exact hA.2.2 R ((pureStabilizer_iff_card_signed hH hI hT).mpr hcount)
    · intro hA
      refine ⟨hA.1, hA.2.1, ?_⟩
      intro R hR
      change PureStabilizer R at hR
      exact hA.2.2 R hR.hermitian hR.idempotent hR.trace_one
        ((pureStabilizer_iff_card_signed hR.hermitian hR.idempotent hR.trace_one).mp hR)
  rw [← hW]
  cases n with
  | zero => omega
  | succ k => exact maximum_witness_purity k

#print axioms lemma2_eigenvalue_bounds
#print axioms eqS4_pauli_inequalities
#print axioms lemmaS1_moment_bounds
#print axioms Moment.eqS6_pauli_gap_sums
#print axioms eqS7_intermediate_spectrum
#print axioms theorem2_maximizer_spectrum
#print axioms maximum_witness_purity
#print axioms theorem2_qubit_inradius
#print axioms maximum_with_explicit_tests

end StabilizerInradius.Check
