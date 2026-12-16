import SieveSampling

set_option autoImplicit false
namespace GoldbachZfcReduction.SievePolynomial
noncomputable section
open Finset Real ReflectionWave WaveEnergy SieveSampling
open scoped ComplexConjugate

def poly (s : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) :=
  ∑ n ∈ s, a n * phase (n*x)

def diff (a : ℕ → ℂ) (n : ℕ) := a n * ((2*π*n:ℝ) * Complex.I)

theorem cont (s : Finset ℕ) (a : ℕ → ℂ) : Continuous (poly s a) :=
  continuous_finset_sum _ fun n _ => continuous_const.mul (continuous_phase n)

theorem term (n m : ℕ) (a b : ℂ) :
    (∫ t in (0:ℝ)..1, a*phase (n*t)*conj (b*phase (m*t))) =
      if n=m then a*conj b else 0 := by
  have he : ∀ t : ℝ, a*phase (n*t)*conj (b*phase (m*t)) =
      (a*conj b)*(phase (n*t)*conj (phase (m*t))) := by
    intro t
    rw [map_mul]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,char_integral]
  split <;> simp

theorem parseval (s : Finset ℕ) (a : ℕ → ℂ) :
    (∫ t in (0:ℝ)..1, ‖poly s a t‖^2) = ∑ n ∈ s, ‖a n‖^2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_pow,← Complex.mul_conj',poly,map_sum,sum_mul]
  simp only [mul_sum]
  let F := fun (n m : ℕ) (t : ℝ) => a n*phase (n*t)*conj (a m*phase (m*t))
  have ht : ∀ n m, Continuous (F n m) := by
    intro n m
    exact (continuous_const.mul (continuous_phase n)).mul
      ((continuous_const.mul (continuous_phase m)).star)
  rw [intervalIntegral.integral_finset_sum (f:=fun n t => ∑ m ∈ s, F n m t)
    (fun n _ => (continuous_finset_sum _ (fun m _ => ht n m)).intervalIntegrable _ _)]
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [intervalIntegral.integral_finset_sum (f:=F n) (fun m _ => (ht n m).intervalIntegrable _ _)]
  simp only [F,term,sum_ite_eq,if_pos hn,Complex.ofReal_pow,Complex.mul_conj']

theorem deriv (s : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (poly s a) (poly s (diff a) x) x := by
  refine HasDerivAt.sum (A:=fun n (t:ℝ) => a n * phase (n*t)) (u:=s)
    (A':=fun n => diff a n * phase (n*x)) fun n _ => ?_
  have he := (((((hasDerivAt_id' x).const_mul (n:ℝ)).const_mul (2*π)).ofReal_comp.mul_const
    Complex.I).cexp).const_mul (a n)
  simp only [mul_one] at he
  unfold diff phase
  convert he using 1
  ring

theorem diff_energy {M : ℕ} {s : Finset ℕ} (hs : ∀ n ∈ s, n ≤ M) (a : ℕ → ℂ) :
    (∑ n ∈ s, ‖diff a n‖^2) ≤ (2*π*M)^2 * ∑ n ∈ s, ‖a n‖^2 := by
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [diff,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),Complex.norm_I,mul_one,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hs n hn) (by positivity)) _) (by positivity)

theorem integrated_loss {M : ℕ} (hm : 0 < M) {s : Finset ℕ}
    (hs : ∀ n ∈ s, n ≤ M) (a : ℕ → ℂ) :
    (∫ t in (0:ℝ)..1, loss (2*π*M) (poly s a) (poly s (diff a)) t) ≤
      4*π*M * ∑ n ∈ s, ‖a n‖^2 := by
  have hp : 0 < 2*π*M := by positivity
  unfold loss
  rw [intervalIntegral.integral_add
    ((continuous_const.mul ((cont s a).norm.pow 2)).intervalIntegrable _ _)
    ((continuous_const.mul ((cont s (diff a)).norm.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,parseval,parseval]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (diff_energy hs a) (inv_nonneg.mpr hp.le))).trans
  rw [← mul_assoc,sq (2*π*M),inv_mul_cancel_left₀ hp.ne']
  exact le_of_eq (by ring)

theorem sampling {M : ℕ} (hm : 0 < M) {s : Finset ℕ}
    (hs : ∀ n ∈ s, n ≤ M) (a : ℕ → ℂ) {ι : Type*}
    (u : Finset ι) (x : ι → ℝ) {δ : ℝ} (hp : 0 < δ)
    (hb : ∀ i ∈ u, 0 ≤ x i ∧ x i+δ ≤ 1)
    (hg : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → x i+δ ≤ x j ∨ x j+δ ≤ x i) :
    (∑ i ∈ u, ‖poly s a (x i)‖^2) ≤ (δ⁻¹ + 4*π*M) * ∑ n ∈ s, ‖a n‖^2 := by
  have hB : 0 < 2*π*M := by positivity
  have hy := sum_le_sum (s:=u) fun i _ => SieveSampling.one (a:=x i) hB hp
    (cont s a) (cont s (diff a)) (deriv s a)
  rw [sum_add_distrib,← mul_sum] at hy
  have hf := pack u x hp hb hg ((cont s a).norm.pow 2) (fun _ => sq_nonneg _)
  have hl := pack u x hp hb hg
    (show Continuous (loss (2*π*M) (poly s a) (poly s (diff a))) from
      (continuous_const.mul ((cont s a).norm.pow 2)).add
      (continuous_const.mul ((cont s (diff a)).norm.pow 2)))
    (fun _ => by unfold loss; positivity)
  rw [parseval] at hf
  rw [add_mul]
  exact hy.trans (add_le_add (mul_le_mul_of_nonneg_left hf (by positivity))
    (hl.trans (integrated_loss hm hs a)))

end

#print axioms cont
#print axioms term
#print axioms parseval
#print axioms deriv
#print axioms diff_energy
#print axioms integrated_loss
#print axioms sampling
end GoldbachZfcReduction.SievePolynomial
