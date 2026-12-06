import StabilizerInradius.Witnesses.NormalizedBlocks
import StabilizerInradius.Witnesses.ReferenceWitness

/-! The reference witness in Eq. (9) belongs to W. Compactness supplies an attained
maximum γ ≥ Tr(A_F²) = 2 and extremal eigenpairs for Lemma 2. -/

namespace StabilizerInradius

/-- The explicit A_F is a witness against every pure stabilizer preparation. -/
theorem referenceWitness_mem (n : ℕ) : referenceWitness n ∈ W (n+1) :=
  ⟨referenceAt_hermitian n _, referenceAt_trace n _, fun _ hR => referenceAt_stabilizer_nonneg _ hR⟩

/-- Eq. (9) gives γ ≥ 2. Compactness gives A ∈ W with Tr(B²) ≤ Tr(A²) for every B ∈ W. -/
theorem exists_purity_max_ge_two (n : ℕ) :
    ∃ A ∈ W (n+1), 2 ≤ purity A ∧ ∀ B ∈ W (n+1), purity B ≤ purity A := by
  have hF := referenceWitness_mem n
  obtain ⟨A,hA,hmax⟩ := exists_purity_max (W_compact (n+1)) ⟨_, hF⟩
  refine ⟨A,hA,?_,hmax⟩
  have he : purity (referenceWitness n) = 2 := by
    unfold purity referenceWitness
    rw [referenceAt_purity]
    norm_num
  exact he ▸ hmax _ hF

/-- Compactness also gives witnesses attaining the largest and the smallest
eigenvalues across W, as used in the manuscript's extremal choices. -/
theorem W_spectral_extrema (n : ℕ) :
    ∃ lo ∈ unitEigenpairs (W (n+1)), ∃ hi ∈ unitEigenpairs (W (n+1)),
    ∀ u ∈ unitEigenpairs (W (n+1)),
      rayleigh lo.1 lo.2 ≤ rayleigh u.1 u.2 ∧ rayleigh u.1 u.2 ≤ rayleigh hi.1 hi.2 := by
  let _ : Nonempty (BasisIndex (n+1)) := ⟨zeroString (n+1)⟩
  exact exists_spectral_extrema (W_compact (n+1)) ⟨_,referenceWitness_mem n⟩ (fun _ h => h.1)


theorem two_le_maximizer_purity {n : ℕ} {A : Op (n+1)}
    (hmax : ∀ B ∈ W (n+1), purity B ≤ purity A) : 2 ≤ purity A := by
  obtain ⟨C,hC,hC2,_⟩ := exists_purity_max_ge_two n
  exact hC2.trans (hmax C hC)

end StabilizerInradius
