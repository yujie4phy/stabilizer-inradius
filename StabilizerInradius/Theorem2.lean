import StabilizerInradius.Lemma2EigenvalueBounds
import StabilizerInradius.LemmaS1MomentBounds
import StabilizerInradius.Theorem2.MaximizerSpectrum

/-! # Theorem 2. The multiqubit stabilizer inradius

The logical order of the three declarations is the equality case, the attained maximum,
then its reciprocal. To read backwards, start at theorem2_qubit_inradius below. -/

namespace StabilizerInradius

/-- Equality case in the proof of Theorem 2 (th:qubit). Every maximizing witness has
Tr(A²) = 2 and spectrum x⋆, −y⋆ and d − 2 zeros, with d = 2^(n+1).
Equality of characteristic polynomials records the multiplicities, including d = 2. -/
theorem theorem2_maximizer_spectrum {n : ℕ} {A : Op (n+1)} (hA : A ∈ W (n+1))
    (hmax : ∀ B ∈ W (n+1), purity B ≤ purity A) :
    purity A = 2 ∧ A.charpoly = (referenceWitness n).charpoly ∧ A.rank = 2 := by
  obtain ⟨u,l,hul,hext⟩ := qubit_distinct_extrema n hA.1.eigenvalues
  -- Lemma S1 supplies both moment inequalities for this maximizer.
  obtain ⟨hc,hq⟩ := lemmaS1_moment_bounds hA hmax u l hext
  -- Lemma 2 supplies x ≤ x⋆. The spectral comparison then forces every zᵢ to vanish.
  have hx := (lemma2_eigenvalue_bounds hA u).2
  exact reference_charpoly_from_moments hA.1 u l hul hext hA.2.1
    (two_le_maximizer_purity hmax) hx hc hq

/-- Theorem 2 in maximum form. The value 2 is attained, and Tr(B²) ≤ 2 for every B ∈ W. -/
theorem maximum_witness_purity (n : ℕ) : IsGreatest (purity '' W (n+1)) 2 := by
  obtain ⟨A,hA,_,hmax⟩ := exists_purity_max_ge_two n
  have h := (theorem2_maximizer_spectrum hA hmax).1
  refine ⟨⟨A,hA,h⟩, ?_⟩
  rintro _ ⟨B,hB,rfl⟩
  exact (hmax B hB).trans_eq h

/-- Theorem 2 (th:qubit). For every n ≥ 1, c₂,ₙ = 1/2 by Eq. (3) and the attained maximum. -/
theorem theorem2_qubit_inradius (n : ℕ) (hn : 1 ≤ n) : qubitInradius n = 1/2 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [qubitInradius, (maximum_witness_purity k).csSup_eq]
    norm_num

end StabilizerInradius
