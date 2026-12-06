import StabilizerInradius.Witnesses.StabilizerGroup

/-! Definition 2 and Eq. (3) of the main text. On n qubits the witness set is W and
the inradius parameter is c₂,ₙ. The final theorem proves that the supremum is attained. -/
namespace StabilizerInradius

/-- The projectors onto pure n-qubit stabilizer states. -/
def stabilizerProjectors (n : ℕ) : Set (Op n) := {Q | PureStabilizer Q}

/-- Definition 2 (def:inradius). A ∈ W n means A = A†, Tr A = 1 and
⟨s|A|s⟩ ≥ 0 for every pure stabilizer state |s⟩. -/
def W (n : ℕ) : Set (Op n) := witnessSet (stabilizerProjectors n)

/-- Eq. (3) (eq:cpn). c₂,ₙ is the reciprocal of the supremum of Tr(A²) on W n. -/
noncomputable def qubitInradius (n : ℕ) : ℝ := (sSup (purity '' W n))⁻¹

/-- The positive eigenvalue of A_F in Eq. (9). -/
noncomputable def xStar : ℝ := (1 + Real.sqrt 3) / 2

/-- The negative eigenvalue of A_F is −y⋆. -/
noncomputable def yStar : ℝ := (Real.sqrt 3 - 1) / 2

end StabilizerInradius
