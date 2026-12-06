import StabilizerInradius.Witnesses.PauliBasis

namespace StabilizerInradius

/-- A pure projector is stabilizer when every Pauli fixes its ray or takes it
to an orthogonal ray. Hermitian idempotency and trace one specify a pure projector. -/
structure PureStabilizer {n : ℕ} (R : Op n) : Prop where
  hermitian : R.IsHermitian
  idempotent : R * R = R
  trace_one : R.trace = 1
  pauli_action : ∀ a : PauliLabel n,
    pauli n a * R = R ∨ pauli n a * R = -R ∨ R * pauli n a * R = 0

/-- The Hermitian Paulis with either sign. -/
def SignedPauli {n : ℕ} (P : Op n) : Prop :=
  ∃ a : PauliLabel n, P = pauli n a ∨ P = -pauli n a

end StabilizerInradius
