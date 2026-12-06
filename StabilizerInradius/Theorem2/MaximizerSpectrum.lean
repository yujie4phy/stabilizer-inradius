import StabilizerInradius.Theorem2.SpectralComparison
import StabilizerInradius.Witnesses.ReferenceSpectrum
import StabilizerInradius.Algebra.SpectralTraces

/-! Reindex the spectrum away from its two endpoints and apply the scalar theorem.
All four moments in that theorem come from actual matrix traces. -/
open scoped Matrix BigOperators
open StabilizerInradius Polynomial

namespace StabilizerInradius

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

theorem matrix_spectrum_from_moments (hA : A.IsHermitian) (u l : ι) (hul : u ≠ l)
    (hext : ∀ j, hA.eigenvalues l ≤ hA.eigenvalues j ∧ hA.eigenvalues j ≤ hA.eigenvalues u)
    (htrace : A.trace = 1) (hγ : 2 ≤ purity A) (hcap : hA.eigenvalues u ≤ xStar)
    (hc : ((purity A)^2 + 1) / 2 ≤ (A^3).trace.re)
    (hq : ((((purity A : ℂ) • A - A^2)^2).trace.re) ≤
      ((purity A)^2-1)/2 * (purity A - (hA.eigenvalues u + hA.eigenvalues l)^2)) :
    purity A = 2 ∧ hA.eigenvalues u = xStar ∧ hA.eigenvalues l = -yStar ∧
      ∀ i, i ≠ u → i ≠ l → hA.eigenvalues i = 0 := by
  classical
  let s := (Finset.univ.erase u).erase l
  let e := (Fintype.equivFin s).symm
  let z (j : Fin (Fintype.card s)) := hA.eigenvalues (e j)
  have hl : l ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hul.symm, Finset.mem_univ _⟩
  have split (f : ℝ → ℝ) : (∑ i, f (hA.eigenvalues i)) =
      f (hA.eigenvalues u) + f (hA.eigenvalues l) + ∑ j, f (z j) := by
    have tail : (∑ j, f (z j)) = ∑ i ∈ s, f (hA.eigenvalues i) :=
      (e.sum_comp (fun i : s => f (hA.eigenvalues i))).trans (Finset.sum_coe_sort s (fun i => f (hA.eigenvalues i)))
    rw [tail, ← Finset.add_sum_erase Finset.univ (fun i => f (hA.eigenvalues i)) (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ hl, add_assoc]
  have h1 := trace_spectrum hA
  rw [htrace, Complex.one_re] at h1
  have h1' := (split id).symm.trans h1.symm
  have h2 := (purity_spectrum hA).trans (split (fun v => v^2))
  rw [trace_power_spectrum hA 3, split (fun v => v^3)] at hc
  -- For each eigenvalue λ, the quartic trace contributes λ²(γ − λ)². Isolate x and −y.
  rw [trace_quartic_spectrum hA, split (fun v => v^2*(purity A-v)^2)] at hq
  obtain ⟨hpur,hu,hlow,hz⟩ := spectrum_from_moments z (γ := purity A) (x := hA.eigenvalues u)
    (y := -hA.eigenvalues l) (by simpa using h1') (by simpa using h2) hγ
    (by simpa using (hext u).1) (fun j => by simpa [z] using hext (e j))
    hcap (by simpa using hc) (by simpa [sub_eq_add_neg] using hq)
  refine ⟨hpur,hu,by linarith only [hlow],?_⟩
  intro i hneU hneL
  have hi : i ∈ s := Finset.mem_erase.mpr ⟨hneL,Finset.mem_erase.mpr ⟨hneU,Finset.mem_univ i⟩⟩
  simpa [z] using hz (e.symm ⟨i,hi⟩)

/-- Factor the characteristic polynomial, with a factor X for every remaining label. -/
theorem charpoly_of_endpoint_spectrum (hA : A.IsHermitian) (u l : ι) (hul : u ≠ l)
    (hu : hA.eigenvalues u = xStar) (hl : hA.eigenvalues l = -yStar)
    (hz : ∀ i, i ≠ u → i ≠ l → hA.eigenvalues i = 0) :
    A.charpoly = (X - C (xStar : ℂ)) * (X + C (yStar : ℂ)) * X ^ (Fintype.card ι-2) := by
  classical
  let f (i : ι) := X - C (hA.eigenvalues i : ℂ)
  let s := (Finset.univ.erase u).erase l
  have hlmem : l ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hul.symm,Finset.mem_univ _⟩
  have htail : ∏ i ∈ s, f i = (X : ℂ[X]) ^ s.card := by
    calc
      _ = ∏ _i ∈ s, (X : ℂ[X]) := by
        apply Finset.prod_congr rfl
        intro i hi
        obtain ⟨hneL,hi'⟩ := Finset.mem_erase.mp hi
        simp [f, hz i (Finset.mem_erase.mp hi').1 hneL]
      _ = _ := Finset.prod_const _
  have hs : s.card = Fintype.card ι-2 := by
    rw [show s = (Finset.univ.erase u).erase l from rfl, Finset.card_erase_of_mem hlmem,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    omega
  rw [hA.charpoly_eq]
  change (∏ i, f i) = _
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ u), ← Finset.mul_prod_erase _ f hlmem,
    htail, hs, ← mul_assoc]
  simp [f, hu, hl]

theorem rank_of_endpoint_spectrum (hA : A.IsHermitian) (u l : ι) (hul : u ≠ l)
    (hu : hA.eigenvalues u = xStar) (hl : hA.eigenvalues l = -yStar)
    (hz : ∀ i, i ≠ u → i ≠ l → hA.eigenvalues i = 0) : A.rank = 2 := by
  classical
  have hs : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx : xStar ≠ 0 := by unfold xStar; linarith
  have hy : -yStar ≠ 0 := by unfold yStar; linarith
  have hlabels : Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0) = {u,l} := by
    ext i
    by_cases hi : i = u
    · simp [hi,hu,hx]
    by_cases hj : i = l
    · simp [hj,hl,hy]
    simp [hi,hj,hz i hi hj]
  rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype, hlabels]
  simp [hul]

/-- There are at least two basis indices on a register with a distinguished qubit. -/
theorem qubit_distinct_extrema (n : ℕ) (f : BasisIndex (n+1) → ℝ) :
    ∃ u l, u ≠ l ∧ ∀ j, f l ≤ f j ∧ f j ≤ f u := by
  let _ : Nontrivial (BasisIndex (n+1)) :=
    ⟨⟨(0, zeroString n), (1, zeroString n), by intro h; exact Fin.zero_ne_one (congrArg Prod.fst h)⟩⟩
  exact exists_distinct_extrema f

/-- Equality case of Theorem 2. The two moments (S5) and x ≤ x⋆ fix every eigenvalue
and hence the characteristic polynomial and rank of a maximizing witness. -/
theorem reference_charpoly_from_moments {n : ℕ} {A : Op (n+1)} (hA : A.IsHermitian)
    (u l : BasisIndex (n+1)) (hul : u ≠ l)
    (hext : ∀ i, hA.eigenvalues l ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ hA.eigenvalues u)
    (htrace : A.trace = 1) (hγ : 2 ≤ purity A) (hcap : hA.eigenvalues u ≤ xStar)
    (hc : ((purity A)^2 + 1) / 2 ≤ (A^3).trace.re)
    (hq : ((((purity A : ℂ) • A - A^2)^2).trace.re) ≤
      ((purity A)^2-1)/2 * (purity A - (hA.eigenvalues u + hA.eigenvalues l)^2)) :
    purity A = 2 ∧ A.charpoly = (referenceWitness n).charpoly ∧ A.rank = 2 := by
  obtain ⟨hpur,hu,hl,hz⟩ := matrix_spectrum_from_moments hA u l hul hext htrace hγ hcap hc hq
  refine ⟨hpur, ?_, rank_of_endpoint_spectrum hA u l hul hu hl hz⟩
  rw [charpoly_of_endpoint_spectrum hA u l hul hu hl hz, referenceWitness_charpoly, card_basis]
  have hp : 0 < 2^n := Nat.two_pow_pos n
  congr 2
  rw [pow_succ]
  omega

end StabilizerInradius
