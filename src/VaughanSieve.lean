import SieveGauss
import BVMean

set_option autoImplicit false
namespace GoldbachZfcReduction.VaughanSieve
noncomputable section
open Finset SieveFarey SievePolynomial BVConductor
open scoped ComplexConjugate Classical

abbrev Index := (q : ℕ) × DirichletCharacter ℂ q
def family (Q : ℕ) : Finset Index := (Icc 1 Q).sigma primitive
def wt (i : Index) := (i.1:ℝ)/i.1.totient
def line (s : Finset ℕ) (a : ℕ → ℂ) (i : Index) := ∑ n ∈ s, a n * i.2 n
def energy (s : Finset ℕ) (a : ℕ → ℂ) := ∑ n ∈ s, ‖a n‖^2
def cost (Q M : ℕ) := (Q:ℝ)^2 + 4*Real.pi*M
def budget (Q M : ℕ) (s : Finset ℕ) (a : ℕ → ℂ) := cost Q M * energy s a

theorem wt_nonneg (i : Index) : 0 ≤ wt i := by unfold wt; positivity

theorem budget_nonneg (Q M : ℕ) (s : Finset ℕ) (a : ℕ → ℂ) :
    0 ≤ budget Q M s a := by
  unfold budget energy cost
  positivity

theorem one_level {q : ℕ} (hq : 0 < q) (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ χ ∈ primitive q, wt ⟨q,χ⟩ * ‖line s a ⟨q,χ⟩‖^2) ≤
      ∑ u ∈ SieveFarey.units q, ‖poly s (fun n => conj (a n)) (coord ⟨q,u⟩)‖^2 := by
  letI : NeZero q := ⟨hq.ne'⟩
  let F := fun u : (ZMod q)ˣ => poly s (fun n => conj (a n)) (coord ⟨q,u⟩)
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [SieveFarey.full]
  apply le_of_mul_le_mul_left _ hp
  change _ ≤ (q.totient:ℝ) * ∑ u, ‖F u‖^2
  rw [← Paper4Spectrum.energy,mul_sum]
  refine le_trans (b:=∑ χ ∈ primitive q, ‖Paper4Spectrum.hat F χ‖^2) ?_
    (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _))
  refine sum_le_sum fun χ hχ => le_of_eq ?_
  have he := (mem_filter.mp hχ).2
  unfold F
  rw [SieveGauss.transformed _ _ he,norm_mul,mul_pow,SieveGauss.magnitude he,RCLike.norm_conj]
  change (q.totient:ℝ)*(q/q.totient * ‖∑ n ∈ s, a n * χ n‖^2) = _
  rw [← mul_assoc,mul_div_cancel₀ _ hp.ne',mul_comm]

/-- Multiplicative large sieve for arbitrary complex weights. -/
theorem sieve {Q M : ℕ} (hq : 0 < Q) (hm : 0 < M)
    {s : Finset ℕ} (hs : ∀ n ∈ s, n ≤ M) (a : ℕ → ℂ) :
    (∑ i ∈ family Q, wt i * ‖line s a i‖^2) ≤ budget Q M s a := by
  have he := additive hq hm hs (fun n => conj (a n))
  rw [sites,sum_sigma] at he
  simp only [RCLike.norm_conj] at he
  rw [family,sum_sigma]
  exact (sum_le_sum fun q h => one_level (q:=q) (mem_Icc.mp h).1 s a).trans he

theorem target (X Q : ℕ) :
    BVMean.T X Q = ∑ i ∈ family Q, wt i * BVMean.raw X i.2 := by
  rw [family,sum_sigma,BVMean.T]
  simp only [mul_sum,wt]

theorem rectangle {Q M N : ℕ} (hq : 0 < Q) (hm : 0 < M) (hn : 0 < N)
    {s t : Finset ℕ} (hs : ∀ m ∈ s, m ≤ M) (ht : ∀ n ∈ t, n ≤ N)
    (a b : ℕ → ℂ) :
    (∑ i ∈ family Q, wt i * (‖line s a i‖ * ‖line t b i‖)) ≤
      Real.sqrt (budget Q M s a * budget Q N t b) := by
  let U := fun i => Real.sqrt (wt i) * ‖line s a i‖
  let V := fun i => Real.sqrt (wt i) * ‖line t b i‖
  have hu : ∀ i, U i ^ 2 = wt i * ‖line s a i‖^2 := by
    intro i; unfold U; rw [mul_pow,Real.sq_sqrt (wt_nonneg i)]
  have hv : ∀ i, V i ^ 2 = wt i * ‖line t b i‖^2 := by
    intro i; unfold V; rw [mul_pow,Real.sq_sqrt (wt_nonneg i)]
  have hw : ∀ i, U i * V i = wt i * (‖line s a i‖ * ‖line t b i‖) := by
    intro i; unfold U V; rw [mul_mul_mul_comm,Real.mul_self_sqrt (wt_nonneg i)]
  have hh := sum_mul_sq_le_sq_mul_sq (family Q) U V
  simp_rw [hu,hv,hw] at hh
  apply Real.le_sqrt_of_sq_le
  exact hh.trans (mul_le_mul (sieve hq hm hs a) (sieve hq hn ht b)
    (sum_nonneg fun i _ => mul_nonneg (wt_nonneg _) (sq_nonneg _)) (budget_nonneg ..))

end

#print axioms wt_nonneg
#print axioms budget_nonneg
#print axioms one_level
#print axioms sieve
#print axioms target
#print axioms rectangle
end GoldbachZfcReduction.VaughanSieve
