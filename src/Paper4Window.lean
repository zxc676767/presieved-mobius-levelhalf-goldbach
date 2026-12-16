import Paper4Period

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Window
noncomputable section
open Finset Real MeasureTheory intervalIntegral PairDeletion ReflectionWave WaveEnergy Paper4Period
open scoped ComplexConjugate

theorem bounded {r C J : ℝ} (hr : 0 < r) (hu : r ≤ 1/2) (X : ℕ) (w : ℕ → ℝ)
    (η : ℝ → ℝ) (hc : Continuous η) (hz : ∀ t, |t| ≤ r → η t = 1)
    (ha : ∀ t, |η t - 1| ≤ J)
    (hb : ∀ t, r ≤ |t| → |t| ≤ 1/2 → ‖wave X w t‖ ≤ C/|t|^4) :
    ‖(∫ t in (-(1/2):ℝ)..(1/2), (η t:ℂ)*main X w t) - (overlap X w:ℂ)‖ ≤
      2*(J*C^2/(7*r^7)) := by
  have hw := cont X w
  have ht : Continuous (fun t => (η t:ℂ)*main X w t) := (Complex.continuous_ofReal.comp hc).mul hw
  rw [← centered,← intervalIntegral.integral_sub (ht.intervalIntegrable _ _) (hw.intervalIntegrable _ _)]
  rw [← Real.sq_sqrt (show 0 ≤ J by exact (abs_nonneg _).trans (ha 0)),← mul_pow]
  refine two_tails hr hu _ (ht.sub hw) ?_ ?_
  · intro t h
    simp [hz t h]
  · intro t h1 h2
    have h := ha t
    change ‖(η t:ℂ)*main X w t - main X w t‖ ≤ _
    rw [← sub_one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,mul_pow,Real.sq_sqrt ((abs_nonneg _).trans h),mul_div_assoc]
    refine mul_le_mul h ?_ (norm_nonneg _) ((abs_nonneg _).trans h)
    rw [main,norm_mul,norm_pow,RCLike.norm_conj,modulus,mul_one]
    simpa only [div_pow,← pow_mul] using pow_le_pow_left₀ (norm_nonneg _) (hb t h1 h2) 2

theorem restrict_window {D : ℝ} (hd' : D ≤ 1/2)
    {f : ℝ → ℂ} (hc : Continuous f) (hs : ∀ t, D ≤ |t| → f t = 0) :
    (∫ t in -D..D, f t) = ∫ t in (-(1/2):ℝ)..(1/2), f t := by
  have hl : (∫ t in (-(1/2):ℝ)..-D, f t) = 0 := by
    refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℂ)) ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le (neg_le_neg hd')]
    exact fun t ht => hs t (by linarith [ht.2,neg_le_abs t])
  have hr : (∫ t in D..(1/2), f t) = 0 := by
    refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℂ)) ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hd']
    exact fun t ht => hs t (ht.1.trans (le_abs_self t))
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable (-(1/2)) (-D))
    (hc.intervalIntegrable _ _), ← integral_add_adjacent_intervals (hc.intervalIntegrable (-D) D)
    (hc.intervalIntegrable D (1/2)),hl,hr,zero_add,add_zero]

theorem cell {g : ℝ → ℝ} (hg : Differentiable ℝ g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t, ‖deriv g t‖ ≤ B) {N : ℕ} (hn : 0 < N) (k : ℕ) :
    ‖g (k/N) - (N:ℝ)*(∫ t in (k:ℝ)/N..((k+1:ℕ):ℝ)/N, g t)‖ ≤ B/N := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  let x : ℝ := k/N
  let y : ℝ := ((k+1:ℕ):ℝ)/N
  have he : y - x = 1/N := by unfold y x; push_cast; ring
  have hxy : x ≤ y := sub_nonneg.mp (he.symm ▸ (show (0:ℝ) ≤ 1/N by positivity))
  have hu : ‖∫ t in x..y, (N:ℝ)*g x - (N:ℝ)*g t‖ ≤ B * |y-x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hxy] at ht
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hg z)
      (fun z _ => hb z) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (Set.mem_univ t) (Set.mem_univ x)
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg hp.le]
    refine (mul_le_mul_of_nonneg_left hh hp.le).trans ?_
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ht.1.le)]
    have hw : -(x-t) ≤ 1/N := by linarith [ht.2]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hB) hp.le).trans ?_
    exact le_of_eq (by field_simp)
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_const.mul hg.continuous).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    he,abs_of_pos (by positivity : (0:ℝ) < 1/N),
    show 1/(N:ℝ)*(N*g x) = g x by field_simp, ← mul_div_assoc,mul_one] at hu
  exact hu

theorem riemann {g : ℝ → ℝ} (hg : Differentiable ℝ g) (hz : g 0 = 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ t, ‖deriv g t‖ ≤ B) {N : ℕ} (hn : 0 < N)
    (w : ℕ → ℝ) (hw : ∀ n ∈ domain (2*N), w n * w (2*N-n) = g (n/N)) :
    ‖overlap (2*N) w - (N:ℝ)*(∫ t in (0:ℝ)..2, g t)‖ ≤ 2*B := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  let a : ℕ → ℝ := fun n => n/N
  have hi := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=a) (n:=2*N)
    (fun k _ => hg.continuous.intervalIntegrable (a k) (a (k+1)))
  have he : a (2*N) = 2 := by unfold a; push_cast; field_simp
  rw [show a 0 = 0 by simp [a],he] at hi
  have hs : overlap (2*N) w = ∑ n ∈ range (2*N), g (a n) := by
    unfold overlap
    refine (sum_congr rfl hw).trans (sum_subset (fun n h => mem_range.mpr (inside.mp h).2) ?_)
    intro n h h'
    have ht : n = 0 := by
      rw [inside] at h'
      rw [mem_range] at h
      omega
    simp [a,ht,hz]
  rw [hs,← hi,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (s:=range (2*N))
    (fun k _ => cell hg hB hb hn k)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by field_simp; ring)

theorem corrected {g : ℝ → ℝ} (hg : Differentiable ℝ g) (hg0 : g 0 = 0)
    {B : ℝ} (hB : 0 ≤ B) (hB' : ∀ t, ‖deriv g t‖ ≤ B) {N : ℕ} (hn : 0 < N)
    (w : ℕ → ℝ) (hw : ∀ n ∈ domain (2*N), w n * w (2*N-n) = g (n/N))
    {r D C J : ℝ} (hr : 0 < r) (hD : r ≤ D) (hu : D ≤ 1/2)
    (η : ℝ → ℝ) (hc : Continuous η) (hz : ∀ t, |t| ≤ r → η t = 1)
    (hs : ∀ t, D ≤ |t| → η t = 0) (ha : ∀ t, |η t - 1| ≤ J)
    (hb : ∀ t, r ≤ |t| → |t| ≤ 1/2 → ‖wave (2*N) w t‖ ≤ C/|t|^4) :
    ‖(∫ t in -D..D, (η t:ℂ)*main (2*N) w t) -
      ((N:ℝ)*(∫ t in (0:ℝ)..2, g t) : ℝ)‖ ≤ 2*(J*C^2/(7*r^7)) + 2*B := by
  have ht : Continuous (fun t => (η t:ℂ)*main (2*N) w t) :=
    (Complex.continuous_ofReal.comp hc).mul (cont _ _)
  rw [restrict_window hu ht (fun t h => by simp [hs t h])]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (overlap (2*N) w:ℂ) _).trans
    (add_le_add (bounded hr (hD.trans hu) _ w η hc hz ha hb) ?_)
  rw [← Complex.ofReal_sub,Complex.norm_real]
  exact riemann hg hg0 hB hB' hn w hw

end

#print axioms bounded
#print axioms restrict_window
#print axioms cell
#print axioms riemann
#print axioms corrected
end GoldbachZfcReduction.Paper4Window
