# Theorem 2. The multiqubit stabilizer inradius

## Problem and main result

**Problem.** For *n* ≥ 1 qubits, what is the largest *t* such that every density matrix ρ with Tr(ρ²) ≤ *t* is a convex mixture of pure stabilizer states?
Let 𝒲<sub>2,n</sub> be the set of Hermitian witnesses *A* with Tr(A) = 1 and ⟨s|A|s⟩ ≥ 0 for every pure stabilizer state |s⟩.

**Theorem 2.** The maximum of Tr(A²) over 𝒲<sub>2,n</sub> is 2. Its reciprocal is <i>c</i><sub>2,n</sub> = ½, so the inradius formula gives the sharp purity threshold *t* = 1/(2ⁿ − ½).

**Lemma 2 (eigenvalue bounds).** Every eigenvalue of every *A* ∈ 𝒲<sub>2,n</sub> lies in the interval [(1 − √3)/2, (1 + √3)/2].

**Lemma S1 (moment bounds).** Let *A* attain the maximum γ = Tr(A²), with largest eigenvalue *x* and smallest eigenvalue −*y*. Then

<p align="center">
Tr(A³) ≥ (γ² + 1)/2,<br>
Tr[(γA − A²)²] ≤ (γ² − 1)[γ − (x − y)²]/2.
</p>

An explicit witness gives γ ≥ 2. Together, the lemmas force every maximizer to have one eigenvalue at each endpoint of the interval and 2ⁿ − 2 zeros.

## Motivation

Zhenhuan Liu, Tobias Haug, Qi Ye, Zi-Wen Liu, and Ingo Roth posed the purity-threshold problem that motivated Theorem 2. [Conjecture 1 of *Triangle Criterion*](https://arxiv.org/html/2512.16777v2#Thmconjecture1) · [OpenContexts Problem 5](https://open-context.jan-bulling.com/problems/test-problem-hilbert-schmidt-inradius-of-the-multiqubit-stab)

Our study of contextuality led us to the same inradius problem. We use Theorem 2 to determine exactly how much global depolarizing noise must be added to multiqubit stabilizer preparations before a single noncontextual model can reproduce their statistics for all stabilizer measurements. We will post our manuscript on contextuality here shortly.

<a name="earlier-proof-and-opencontexts"></a>

## The OpenContexts collaboration

Yujie Zhang and Rafael Wagner worked together on the multiqubit stabilizer inradius problem through the OpenContexts research agent project. On 19 November 2026, both posted proofs of <i>c</i><sub>2,n</sub> = ½ from that collaboration. [OpenContexts contribution 5.13](https://open-context.jan-bulling.com/contribution/5.13) · [OpenContexts contribution 5.14](https://open-context.jan-bulling.com/contribution/5.14)

Their inductive proof uses Aronszajn’s inequality and was previously formalized in Lean 4. This repository formalizes the proof in their joint manuscript, which uses the third and fourth moments of a maximizing witness. [Lean formalization of the inductive proof](https://github.com/Chaossssssssss/lean_magic_witness/blob/1c302e2e41b8a54ffc2d98ecd80dd164654a10d8/README.md)

A link to the research agent project page will be added here.

## Reading the proof

Open [Theorem2.lean](StabilizerInradius/Theorem2.lean). The proof of the equality case calls
`lemmaS1_moment_bounds` and `lemma2_eigenvalue_bounds` for the same maximizing witness. Their
outputs enter the spectral comparison. The next declaration proves the attained maximum, and
`theorem2_qubit_inradius` takes its reciprocal.

The [two-page proof guide](docs/theorem-2-explained.pdf) traces the argument backwards from Theorem 2.
To jump from a manuscript equation to its Lean declaration, download the [interactive reading guide](docs/theorem-2-backward.html) and open it in a browser.

| Manuscript | Mathematical statement | Lean source |
| --- | --- | --- |
| Definition 2, Eq. (3) · `def:inradius`, `eq:cpn` | A witness has trace one and nonnegative expectation on each pure stabilizer state. The reciprocal of the largest squared norm defines c₂,ₙ. | [Definitions](StabilizerInradius/Definitions.lean) |
| Eqs. (9), (10) · `eq:AF`, `eq:blocks` | The witness A_F attains purity 2. A block with positive trace is again a witness after normalization. A zero-trace block vanishes. | [Reference witness](StabilizerInradius/Witnesses/ReferenceWitness.lean) · [Witness membership and attainment](StabilizerInradius/Witnesses/Extrema.lean) · [Normalized blocks](StabilizerInradius/Witnesses/NormalizedBlocks.lean) |
| Lemma 2 · `lem:eig` | Every eigenvalue of every witness belongs to [−y⋆, x⋆]. | [Lemma2EigenvalueBounds](StabilizerInradius/Lemma2EigenvalueBounds.lean) |
| Eq. (S1) · `eq:paulisums` | Pauli orthogonality and twirling turn the coefficient sums into traces. | [Pauli basis](StabilizerInradius/Witnesses/PauliBasis.lean) |
| Eqs. (S2a,b), (S3) · `eq:Alower`, `eq:Aupper`, `eq:topvec` | On the top eigenvector the one-outcome estimate is λmax(Aₐ±) ≥ (x+y)(1±θₐ)/2 − y. Lean uses the quadratic-form consequences and the resulting Hilbert–Schmidt bound. | [Hermitian forms](StabilizerInradius/Algebra/HermitianForms.lean) · [Projected eigenvectors](StabilizerInradius/LemmaS1/ProjectedEigenvectors.lean) |
| Eq. (S4) · `eq:eigA` | The two inequalities comparing αₐ and θₐ for one Pauli are proved together in `eqS4_pauli_inequalities`. | [Pauli inequalities](StabilizerInradius/Lemma2/PauliInequalities.lean) |
| Lemma S1, Eq. (S5) · `lem:moments`, `eq:moments` | Tr(A³) ≥ (γ²+1)/2 and Tr[(γA−A²)²] ≤ (γ²−1)[γ−(x−y)²]/2. | [LemmaS1MomentBounds](StabilizerInradius/LemmaS1MomentBounds.lean) |
| Eq. (S6) · `eq:gapsums` | The three sums of rₐ, αₐwₐ and wₐ² used in (S5) are `Moment.eqS6_pauli_gap_sums`. | [Pauli gaps](StabilizerInradius/LemmaS1/PauliGaps.lean) |
| Eq. (S7) · `eq:spec` | Collect the intermediate-eigenvalue terms on the left of the quartic bound. The equality case then forces y = y⋆ and each zᵢ = 0. | [Collected inequality](StabilizerInradius/Theorem2/QuarticMoment.lean) · [Equality](StabilizerInradius/Theorem2/Equality.lean) |
| Theorem 2 · `th:qubit` | The spectrum of every maximizer, the attained maximum 2, and c₂,ₙ = 1/2. | [Theorem 2](StabilizerInradius/Theorem2.lean) |

The references follow the supplied manuscript and its revised supplemental proof, which includes the displayed pair (S2a,b).
The supplemental lemma counter starts at S1. In the code, `n+1` means one distinguished qubit and `n` additional qubits.
The geometric purity corollary in the paper uses the separate inradius formula.

## Checking the proof

Use the Lean version in `lean-toolchain` and the mathlib revision in `lake-manifest.json`.
From the directory containing `lakefile.toml`, run

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

The last command prints the axioms of the main results and checks the maximum once more with all witness conditions spelled out.
The printed axioms are `propext`, `Classical.choice` and `Quot.sound`.
For a separate kernel replay of the project's compiled modules, run `LEAN_NUM_THREADS=1 lake env leanchecker -v StabilizerInradius`.

The first verified version is tagged `v0.1.0`. The [verification record](docs/theorem-2-build-audit.txt) identifies the exact proof archive used for that check by its SHA-256 digest. The archive is attached to the [v0.1.0 release](https://github.com/yujie4phy/stabilizer-inradius/releases/tag/v0.1.0).

## Source attribution

Some of the finite-dimensional matrix arguments in [HermitianForms.lean](StabilizerInradius/Algebra/HermitianForms.lean)
were adapted from MatrixCore, MatrixTheory, PureState and BlockTrace in the cited upstream revision.
Their proofs are included in this project. [OpenContext 5.14 source](https://github.com/Chaossssssssss/lean_magic_witness/tree/1c302e2e41b8a54ffc2d98ecd80dd164654a10d8/src) · [Apache 2.0 license](licenses/OpenContext-Apache-2.0.txt)
