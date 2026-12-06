import StabilizerInradius.Definitions
import StabilizerInradius.Witnesses.PauliBlocks
import StabilizerInradius.Witnesses.ComputationalBasis
import StabilizerInradius.Witnesses.PauliPostselection

/-! The normalized witness set of the manuscript. -/
namespace StabilizerInradius

theorem stabilizer_pauliTests (n : ℕ) : PauliTests (stabilizerProjectors n) where
  basis := computational_pure n
  postselect := by
    intro R hR a s hs
    let P := (s : ℂ) • pauli n a
    have hP : SignedPauli P := by
      refine ⟨a, ?_⟩
      rcases hs with rfl | rfl <;> simp [P]
    exact pauli_postselect_ray hR hP

theorem witness_pauli_coordinate {n : ℕ} {A : Op n} (hA : A ∈ W n)
    (a : PauliLabel n) : |(pauli n a * A).trace.re| ≤ 1 := by
  simpa only [hA.2.1, Complex.one_re] using
    testCone_coord_bound (stabilizer_pauliTests n) ⟨hA.1, hA.2.2⟩ a

/-- Eq. (10) (eq:blocks). For tₐ± = Tr(Aₐ±), a positive tₐ± gives Aₐ±/tₐ± ∈ W n;
at tₐ± = 0 the entire block vanishes. The normalized block acts on the same n qubits. -/
theorem eq10_normalized_pauli_block {n : ℕ} {A : Op n} (hA : A ∈ W n)
    (a : PauliLabel n) {s : ℝ} (hs : signed s) :
    let B := sandwich (jointOutcome n a s) A
    (B = 0 ∧ B.trace = 0) ∨ (0 < B.trace.re ∧ B.trace.re⁻¹ • B ∈ W n) :=
  witness_block (stabilizer_pauliTests n) hA a hs

/-- Trace in Eq. (10). tₐ± = (1 ± αₐ)/2, where αₐ = Tr(APₐ). -/
theorem witness_block_trace {n : ℕ} {A : Op n} (hA : A ∈ W n)
    (a : PauliLabel n) {s : ℝ} (hs : signed s) :
    (sandwich (jointOutcome n a s) A).trace = (1 + (s : ℂ) * (A * pauli n a).trace) / 2 := by
  rw [sandwich_trace A a hs, hA.2.1, Matrix.trace_mul_comm]

theorem W_compact (n : ℕ) : IsCompact (W n) := compact_of_pauliTests (stabilizer_pauliTests n)

end StabilizerInradius
