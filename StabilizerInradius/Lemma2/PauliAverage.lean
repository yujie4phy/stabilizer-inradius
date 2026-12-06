import StabilizerInradius.Algebra.HermitianForms
import StabilizerInradius.Lemma2.PauliInequalities

open scoped BigOperators Matrix
open Matrix StabilizerInradius StabilizerInradius.Forms
namespace StabilizerInradius

/-- Real Parseval, in the convention used for the Hermitian Pauli coordinates. -/
lemma realPauliPair {n : ℕ} {F G : Op n} (hF : F.IsHermitian) (hG : G.IsHermitian) :
    ∑ a, (pauli n a * F).trace.re * (pauli n a * G).trace.re =
      (2:ℝ)^n * (F*G).trace.re := by
  have h := congrArg Complex.re (eqS1_pauli_parseval n F G)
  have hcast : (2:ℂ)^n = ((2:ℝ)^n : ℝ) := by norm_cast
  simpa only [Complex.re_sum, Complex.mul_re, hcast, Complex.ofReal_im, Complex.ofReal_re,
    trace_mul_im_zero (pauli_hermitian n _) hF, trace_mul_im_zero (pauli_hermitian n _) hG,
    zero_mul, sub_zero] using h

private lemma qf_sum {ι κ : Type*} [Fintype ι] (S : Finset κ)
    (B : κ → Matrix ι ι ℂ) (z : ι → ℂ) :
    qf (∑ a ∈ S, B a) z = ∑ a ∈ S, qf (B a) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [qf]
  | @insert a S ha ih => simp only [Finset.sum_insert ha, qf_add_matrix, ih]

private lemma pauli_quadratic_twirl {n : ℕ} (C : Op n) (v : BasisIndex n → ℂ)
    (hv : normSq v = 1) :
    (∑ a, qf C (pauli n a *ᵥ v)) = (2:ℝ)^n * C.trace.re := by
  have ht := congrArg (fun X : Op n => qf X v) (eqS1_pauli_twirl n C)
  change qf (∑ a, pauli n a * C * pauli n a) v =
    qf (((2:ℂ)^n * C.trace) • (1 : Op n)) v at ht
  rw [qf_sum] at ht
  have hcast : (2:ℂ)^n = ((2:ℝ)^n : ℝ) := by norm_cast
  have hright : qf (((2:ℂ)^n * C.trace) • (1 : Op n)) v = (2:ℝ)^n * C.trace.re := by
    simp only [qf, Matrix.smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      dot_self_complex, hv, Complex.ofReal_one, mul_one]
    rw [hcast, Complex.re_ofReal_mul]
  rw [← hright, ← ht]
  exact Finset.sum_congr rfl fun a _ => (qf_block (pauli_hermitian n a) C v).symm

/-- Proof of Lemma 2 after Eq. (S4). For E = |φ⟩⟨φ| at the positive extremum,
x² Tr[(A − E)²] ≤ y(2x + 1)(x − 1). The sums use both Pauli identities (S1).
Lean allows either extremum by taking C = τA and t = λmax(C). -/
theorem averaged_endpoint {n : ℕ} {C : Op n} (hC : C.IsHermitian)
    {τ t k : ℝ} (hτ : τ^2=1) (htr : C.trace.re=τ) (ht : 0 ≤ t) (hk : 0 ≤ k)
    (v : BasisIndex n → ℂ) (hv : normSq v=1) (heig : C *ᵥ v = t • v)
    (hlo : ∀ u, -k*normSq u ≤ qf C u)
    (hcoord : ∀ a, |τ*(pauli n a*C).trace.re| ≤ 1)
    (hplus : ∀ a, qf (block (plus (pauli n a)) C) v ≤
        t*((1+τ*(pauli n a*C).trace.re)/2)*qf (plus (pauli n a)) v)
    (hminus : ∀ a, qf (block (minus (pauli n a)) C) v ≤
        t*((1-τ*(pauli n a*C).trace.re)/2)*qf (minus (pauli n a)) v) :
    t^2*((C^2).trace.re + 1-2*τ*t) ≤ k*(2*τ*t^2-t-τ) := by
  let d : ℝ := 2^n
  let a := fun p => τ*(pauli n p*C).trace.re
  let h := fun p => qf (pauli n p) v
  let u := fun p => qf C (pauli n p *ᵥ v)
  have hp (p : PauliLabel n) : t^2*(a p - h p)^2 ≤ k*(2*t*a p*h p-t*h p^2-u p) := by
    have sp := hplus p
    have sm := hminus p
    have hP := pauli_hermitian n p
    rw [plus_block_eigen hC _ hP v t hv heig, plus_qf, hv] at sp
    rw [minus_block_eigen hC _ hP v t hv heig, ← one_sub_plus, qf_sub_matrix, qf_one, plus_qf, hv] at sm
    apply pauli_pointwise_square ht hk (abs_le.mp (hcoord p)) (involution_expectation hP (pauli_square n p) v hv)
    · have hr := residual_nonnegative hC hP (pauli_square n p) v t k hv heig hlo
      dsimp [u,h]; nlinarith only [hr]
    · dsimp [u,h,a]; nlinarith only [sp]
    · dsimp [u,h,a]; nlinarith only [sm]
  have ha2 : (∑ p, (a p)^2) = d*(C^2).trace.re := by
    simp only [a, mul_pow, hτ, one_mul]
    simpa only [pow_two, d] using realPauliPair hC hC
  have hah : (∑ p, a p*h p) = τ*d*t := by
    have hh := realPauliPair hC (rankOne_hermitian v)
    simp only [trace_mul_rankOne] at hh
    change (∑ p, (pauli n p*C).trace.re * qf (pauli n p) v) = d * qf C v at hh
    rw [qf_of_eigen C v t heig, hv, mul_one] at hh
    simp only [a,h,mul_assoc, ← Finset.mul_sum, hh]
  have hh2 : (∑ p, (h p)^2) = d := by
    have hh := realPauliPair (rankOne_hermitian v) (rankOne_hermitian v)
    rw [← pow_two, trace_rankOne_sq, hv, one_pow, mul_one] at hh
    simpa only [trace_mul_rankOne, h, qf, pow_two] using hh
  have hu : (∑ p, u p) = d*τ := by simpa only [u,d,htr] using pauli_quadratic_twirl C v hv
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => hp p)
  simp_rw [show ∀ p, (a p-h p)^2 = (a p)^2 - 2*(a p*h p) + (h p)^2 from fun _ => by ring,
    show ∀ p, 2*t*a p*h p=2*t*(a p*h p) from fun _ => by ring] at hs
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ha2, hah, hh2, hu] at hs
  have hd : 0 < d := by dsimp [d]; positivity
  apply le_of_mul_le_mul_left (a := d) <;> first | exact hd | nlinarith only [hs]

end StabilizerInradius
