import Paper4Principal
import Paper4Difference

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Cross
noncomputable section
open Finset Real MeasureTheory intervalIntegral Paper4MainError Paper4Principal PairDeletion
open ReflectionWave Paper4Difference WaveEnergy
open ArithmeticFunction (moebius vonMangoldt vonMangoldt_nonneg)

def model (q : ℕ) (M : ℂ) := (M / q.totient) * (moebius q:ℂ)
def price (P R : ℂ) := 2*‖P‖*‖R‖ + ‖R‖^2

theorem difference (S P : ℂ) : ‖S^2 - P^2‖ ≤ price P (S-P) := by
  conv_lhs => rw [show S^2 - P^2 = 2*P*(S-P) + (S-P)^2 by ring]
  refine (norm_add_le _ _).trans ?_
  simp [price,norm_mul,norm_pow]

theorem young (P E U : ℂ) {T : ℝ} (ht : 1 ≤ T) :
    price P (E+U) ≤ T⁻¹ * ‖P‖^2 + 4*T*(‖E‖^2 + ‖U‖^2) := by
  have hp : 0 < T := by linarith
  have h : 2*‖P‖*‖E+U‖ ≤ T⁻¹ * ‖P‖^2 + T*‖E+U‖^2 := by
    rw [← div_eq_inv_mul,← sub_le_iff_le_add,le_div_iff₀ hp]
    nlinarith [sq_nonneg (‖P‖ - T*‖E+U‖)]
  have hs : ‖E+U‖^2 ≤ 2*(‖E‖^2 + ‖U‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le E U) 2).trans ?_
    nlinarith [sq_nonneg (‖E‖ - ‖U‖)]
  unfold price
  nlinarith [le_mul_of_one_le_left (sq_nonneg ‖E+U‖) ht,
    mul_le_mul_of_nonneg_left hs hp.le]

def coeff (N : ℕ) (f : ℝ → ℝ) (t : ℝ) (n : ℕ) : ℂ :=
  ((vonMangoldt n * sample N f n : ℝ):ℂ) * phase (n*t)

def mainWave (N : ℕ) (f : ℝ → ℝ) := wave (2*N) (sample N f)
def cost (q N : ℕ) [NeZero q] (f : ℝ → ℝ) (t : ℝ) :=
  ∑ a : (ZMod q)ˣ, price (model q (mainWave N f t))
    (full (domain (2*N)) (coeff N f t) (a:ZMod q) - model q (mainWave N f t))

def energy (q N : ℕ) [NeZero q] (f : ℝ → ℝ) (F t : ℝ) :=
  errorEnergy q (domain (2*N)) (coeff N f) (mainWave N f) t + q*(6*F*(log N)^2)^2

variable {q N : ℕ} [NeZero q] {f : ℝ → ℝ} {F : ℝ}

theorem coeff_cont (N : ℕ) (f : ℝ → ℝ) (n : ℕ) : Continuous (fun t => coeff N f t n) :=
  continuous_const.mul (continuous_phase _)

theorem cost_cont (q N : ℕ) [NeZero q] (f : ℝ → ℝ) : Continuous (cost q N f) := by
  have hm : Continuous (fun t => model q (mainWave N f t)) :=
    ((continuous_wave _ _).div_const _).mul continuous_const
  refine continuous_finset_sum _ fun a _ => ?_
  have hr : Continuous (fun t => full (domain (2*N)) (coeff N f t) (a:ZMod q)
      - model q (mainWave N f t)) :=
    (continuous_finset_sum _ fun n _ => (coeff_cont N f n).mul continuous_const).sub hm
  exact ((continuous_const.mul hm.norm).mul hr.norm).add (hr.norm.pow _)

theorem energy_cont (q N : ℕ) [NeZero q] (f : ℝ → ℝ) (F : ℝ) :
    Continuous (energy q N f F) :=
  (continuous_error q _ (coeff_cont N f) (continuous_wave _ _)).add continuous_const

theorem price_bound (hn : 2 ≤ N) (hl : 1 ≤ log N) (hq : q ≤ N)
    (hf : ∀ x, ‖f x‖ ≤ F) {T : ℝ} (ht : 1 ≤ T) (t : ℝ) :
    cost q N f t ≤ ((q.totient:ℝ)⁻¹ * T⁻¹) * ‖mainWave N f t‖^2 +
      4*T * energy q N f F t := by
  let s := domain (2*N)
  let b := coeff N f t
  let M := mainWave N f t
  let E := fun a : (ZMod q)ˣ => arc (centered q s b M) (a:ZMod q)
  let K := 6*F*(log N)^2
  have hc : 0 ≤ F := (norm_nonneg _).trans (hf 0)
  have hb : ∀ n, ‖b n‖ ≤ F*vonMangoldt n := by
    intro n
    unfold b coeff sample
    rw [norm_mul,modulus,mul_one,Complex.norm_real,norm_mul,
      Real.norm_of_nonneg vonMangoldt_nonneg,mul_comm]
    exact mul_le_mul_of_nonneg_right (hf _) vonMangoldt_nonneg
  have hh : ‖model q M‖ ≤ ‖M‖ / q.totient := by
    rw [model,← principal,norm_mul,norm_div,Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (principal_bound q)
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have ht' : 0 < T := by linarith
  refine le_trans (b:=∑ a : (ZMod q)ˣ, (T⁻¹ * (‖M‖ / q.totient)^2 +
    4*T*(‖E a‖^2 + K^2))) (sum_le_sum ?_) ?_
  · intro a _
    have he := reconstruction s b M a
    rw [principal,← model] at he
    change price (model q M) (full s b (a:ZMod q) - model q M) ≤ _
    rw [he,add_assoc,add_sub_cancel_left]
    refine (young _ _ _ ht).trans (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh _) (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)))
    exact pow_le_pow_left₀ (norm_nonneg _) (omitted_bound hn hl hq hc hb _) _
  rw [sum_add_distrib,sum_const,← mul_sum,sum_add_distrib,sum_const,card_univ,
    ZMod.card_units_eq_totient,nsmul_eq_mul,nsmul_eq_mul]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.totient_le q : (q.totient:ℝ) ≤ q) (sq_nonneg K))) (by positivity))
  unfold M
  field_simp
  ring

def mean (q N : ℕ) (f : ℝ → ℝ) (C D : ℝ) : Prop :=
  ∀ χ : DirichletCharacter ℂ q, (∫ t in -D..D,
    ‖twist (domain (2*N)) (coeff N f t) (mainWave N f t) χ‖^2) ≤ C*(1+N*D)*(log N)^4

theorem energy_bound {D C : ℝ} (hd : 0 ≤ D) (hu : D ≤ 1/2) (hm : mean q N f C D) :
    (∫ t in -D..D, energy q N f F t) ≤ q*((C+36*F^2)*(1+N*D)*(log N)^4) := by
  have hb := coeff_cont N f
  have hw : Continuous (mainWave N f) := continuous_wave _ _
  unfold energy
  rw [intervalIntegral.integral_add ((continuous_error q _ hb hw).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul]
  refine (add_le_add (level hb hw hd hm) le_rfl).trans ?_
  have he : D - -D ≤ 1+N*D := by linarith [mul_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ)) hd]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by positivity :
    0 ≤ q*(6*F*(log N)^2)^2))).trans (le_of_eq (by ring))

theorem integrated {a b T : ℝ} (hn : 2 ≤ N) (hl : 1 ≤ log N) (hq : q ≤ N)
    (hf : ∀ x, ‖f x‖ ≤ F) (ht : 1 ≤ T) (hab : a ≤ b) :
    (∫ t in a..b, cost q N f t) ≤ ((q.totient:ℝ)⁻¹ * T⁻¹) *
       (∫ t in a..b, ‖mainWave N f t‖^2) + 4*T * (∫ t in a..b, energy q N f F t) := by
  have hw : Continuous (mainWave N f) := continuous_wave _ _
  have h1 : Continuous (fun t => ((q.totient:ℝ)⁻¹ * T⁻¹) * ‖mainWave N f t‖^2) :=
    continuous_const.mul (hw.norm.pow _)
  have h2 : Continuous (fun t => 4*T * energy q N f F t) :=
    continuous_const.mul (energy_cont _ _ _ _)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  exact intervalIntegral.integral_mono_on hab ((cost_cont q N f).intervalIntegrable _ _)
    ((h1.add h2).intervalIntegrable _ _) (fun t _ => price_bound hn hl hq hf ht t)

theorem wave_center (hf : ∀ x, ‖f x‖ ≤ F) {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    (∫ t in -r..r, ‖mainWave N f t‖^2) ≤ 2*r*(2*N*F)^2 := by
  have hw : Continuous (mainWave N f) := continuous_wave _ _
  have hc : 0 ≤ F := (norm_nonneg _).trans (hf 0)
  refine (intervalIntegral.integral_mono_on (neg_le_self hr)
    ((hw.norm.pow _).intervalIntegrable _ _) (_root_.intervalIntegrable_const (c:=(2*(N:ℝ)*F)^2))
    (fun t _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)).trans ?_
  · unfold mainWave wave
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ F ?_).trans ?_)
    · intro n _
      rw [norm_mul,modulus,mul_one,Complex.norm_real]
      exact hf _
    · rw [nsmul_eq_mul]
      have hh := card_le_card (show domain (2*N) ⊆ range (2*N) from
        fun n h => mem_range.mpr (inside.mp h).2)
      rw [card_range] at hh
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hc
  · rw [intervalIntegral.integral_const,smul_eq_mul]
    exact le_of_eq (by ring)

theorem right {r D A : ℝ} (hr : 0 < r) (hd : r ≤ D) (hu : D ≤ 1/2)
    {g : ℝ → ℂ} (hg : Continuous g)
    (hb : ∀ t ∈ Set.Icc r (1/2), ‖g t‖ ≤ A/t^4) :
    (∫ t in r..D, ‖g t‖^2) ≤ A^2/(7*r^7) := by
  refine (intervalIntegral.integral_mono_interval le_rfl hd hu
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((hg.norm.pow _).intervalIntegrable _ _)).trans ?_
  have hh := Paper4Period.right_tail (C:=A) hr (hd.trans hu) (fun t => ((‖g t‖^2:ℝ):ℂ))
    (Complex.continuous_ofReal.comp (hg.norm.pow _)) (by
      intro t ht
      rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [div_pow,← pow_mul] using pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2)
  rw [intervalIntegral.integral_ofReal,Complex.norm_real,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh


theorem combined (hn : 16 ≤ N) (hl : 1 ≤ log N) (hq : q ≤ N)
    (hf : ∀ x, ‖f x‖ ≤ F) (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hc : ContDiff ℝ 4 f) {B : ℝ} (hb : ∀ x, ‖iteratedDeriv 4 f x‖ ≤ B)
    {r D T : ℝ} (hr : 0 < r) (hd : r ≤ D) (hu : D ≤ 1/2) (ht : 1 ≤ T) :
    (∫ t in -D..D, cost q N f t) ≤ (q.totient:ℝ)⁻¹ *
      (T⁻¹ * (2*r*(2*N*F)^2) + 2*((B/(128*(N:ℝ)^3))^2/(7*r^7))) +
        4*T * (∫ t in -r..r, energy q N f F t) + 4 * (∫ t in -D..D, energy q N f F t) := by
  have hm : Continuous (mainWave N f) := continuous_wave _ _
  have hh : 2 ≤ N := by omega
  have h0 := integrated hh hl hq hf ht (neg_le_self hr.le)
  have hp : 0 < T := by linarith
  have h1 := h0.trans (add_le_add (mul_le_mul_of_nonneg_left
    (wave_center hf hr.le N) (by positivity)) le_rfl)
  have hw := right (A:=B/(128*(N:ℝ)^3)) hr hd hu hm (by
    intro t h
    have hh := abs_of_pos (hr.trans_le h.1)
    simpa only [hh] using decay hn hs hc hb (t:=t) (by rw [hh]; exact hr.trans_le h.1)
      (by rw [hh]; exact h.2))
  have hv := right (A:=B/(128*(N:ℝ)^3)) hr hd hu (g:=fun t => mainWave N f (-t))
    (hm.comp continuous_neg) (by
    intro t h
    have hh : |-t| = t := by rw [abs_neg,abs_of_pos (hr.trans_le h.1)]
    simpa only [hh] using decay hn hs hc hb (t:=-t) (by rw [hh]; exact hr.trans_le h.1)
      (by rw [hh]; exact h.2))
  rw [intervalIntegral.integral_comp_neg (f:=fun t => ‖mainWave N f t‖^2)] at hv
  have h2 := (integrated hh hl hq hf (le_refl (1:ℝ)) hd).trans
    (add_le_add (mul_le_mul_of_nonneg_left hw (by positivity)) le_rfl)
  have h3 := (integrated hh hl hq hf (le_refl (1:ℝ)) (neg_le_neg hd)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity)) le_rfl)
  have hn0 : 0 ≤ ∫ t in -r..r, energy q N f F t := by
    refine intervalIntegral.integral_nonneg_of_forall (neg_le_self hr.le) fun t =>
      add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have ha : ∀ g : ℝ → ℝ, Continuous g →
      (∫ t in -D..D, g t) = (∫ t in -D..-r, g t) + (∫ t in -r..r, g t) +
        (∫ t in r..D, g t) := by
    intro g hg
    rw [integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  rw [ha _ (cost_cont _ _ _), ha _ (energy_cont _ _ _ _)]
  simp only [inv_one,mul_one] at h2 h3
  linarith only [h1,h2,h3,hn0]

end

#print axioms difference
#print axioms young
#print axioms coeff_cont
#print axioms cost_cont
#print axioms energy_cont
#print axioms price_bound
#print axioms energy_bound
#print axioms integrated
#print axioms wave_center
#print axioms right
#print axioms combined
end GoldbachZfcReduction.Paper4Cross
