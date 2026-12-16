import WaveEnergy
import Mathlib.MeasureTheory.Integral.Periodic

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Period
noncomputable section
open Finset Real MeasureTheory intervalIntegral PairDeletion ReflectionWave WaveEnergy
open scoped ComplexConjugate

/-- The discrete major-arc main wave, with the target frequency removed. -/
def main (X : ℕ) (w : ℕ → ℝ) (t : ℝ) := wave X w t ^ 2 * conj (phase (X*t))

def overlap (X : ℕ) (w : ℕ → ℝ) := ∑ n ∈ domain X, w n * w (X-n)

theorem cont (X : ℕ) (w : ℕ → ℝ) : Continuous (main X w) :=
  ((continuous_wave X w).pow 2).mul (continuous_phase X).star

theorem period (X : ℕ) (w : ℕ → ℝ) : Function.Periodic (main X w) 1 := by
  intro t
  have hp : ∀ n : ℕ, phase (n*(t+1)) = phase (n*t) := by
    intro n
    have he : phase n = 1 := by
      unfold phase
      push_cast
      convert Complex.exp_nat_mul_two_pi_mul_I n using 2
      ring
    rw [mul_add,mul_one,← ReflectionWave.add,he,mul_one]
  simp only [main,wave,hp]

theorem inversion (X : ℕ) (w : ℕ → ℝ) :
    (∫ t in (0:ℝ)..1, main X w t) = (overlap X w:ℂ) := by
  let F := fun (n m : ℕ) (t : ℝ) =>
    ((w n:ℂ)*phase (n*t))*conj ((w m:ℂ)*phase ((X-m:ℕ)*t))
  have ht : ∀ n m, Continuous (F n m) := by
    intro n m
    exact (continuous_const.mul (continuous_phase n)).mul
      ((continuous_const.mul (continuous_phase (X-m))).star)
  have he : ∀ t, main X w t = ∑ n ∈ domain X, ∑ m ∈ domain X, F n m t := by
    intro t
    rw [main,sq,wave,sum_mul_sum,sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun m hm => ?_
    unfold F
    rw [← reflected hm,map_mul,map_mul,Complex.conj_ofReal]
    simp only [starRingEnd_apply,star_star]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finset_sum (f:=fun n t => ∑ m ∈ domain X, F n m t)
    (fun n _ => (continuous_finset_sum _ (fun m _ => ht n m)).intervalIntegrable _ _)]
  rw [overlap,Complex.ofReal_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [intervalIntegral.integral_finset_sum (f:=F n) (fun m _ => (ht n m).intervalIntegrable _ _)]
  simp only [F,WaveEnergy.term]
  rw [sum_eq_single_of_mem (X-n) (flip hn).1]
  · rw [(flip hn).2,if_pos rfl,Complex.ofReal_mul]
  · intro m hm h
    rw [if_neg (show n ≠ X-m by intro he; exact h (by rw [he,(flip hm).2]))]

theorem centered (X : ℕ) (w : ℕ → ℝ) :
    (∫ t in (-(1/2):ℝ)..(1/2), main X w t) = (overlap X w:ℂ) := by
  have he := (period X w).intervalIntegral_add_eq (-(1/2)) 0
  rw [show (-(1/2):ℝ)+1 = 1/2 by norm_num, zero_add] at he
  exact he.trans (inversion X w)

/-- Symmetric truncations through an integer number of periods. -/
theorem repeated (X : ℕ) (w : ℕ → ℝ) (k : ℕ) :
    (∫ t in -(k:ℝ)..k, main X w t) = ((2:ℂ)*k)*(overlap X w:ℂ) := by
  have hi := (period X w).intervalIntegral_add_zsmul_eq (2*k) (-(k:ℝ))
    (fun a b => (cont X w).intervalIntegrable _ _)
  rw [(period X w).intervalIntegral_add_eq _ 0,zero_add,inversion,zsmul_eq_mul,zsmul_eq_mul] at hi
  push_cast at hi
  rw [show -(k:ℝ)+2*k*1 = k by ring] at hi
  exact hi

theorem positive {N : ℕ} (hn : 0 < N) {w : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hmid : 0 < w N) : 0 < overlap (2*N) w := by
  refine sum_pos' (fun n _ => mul_nonneg (hw _) (hw _)) ?_
  refine ⟨N,inside.mpr ⟨hn,by omega⟩,?_⟩
  rw [show 2*N-N=N by omega]
  exact mul_pos hmid hmid

theorem divergent {N : ℕ} (hn : 0 < N) {w : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hmid : 0 < w N) (B : ℝ) :
    ∃ k : ℕ, B < ‖∫ t in -(k:ℝ)..k, main (2*N) w t‖ := by
  have h := positive hn hw hmid
  obtain ⟨k,hk⟩ := exists_nat_gt (B/(2*overlap (2*N) w))
  refine ⟨k,?_⟩
  rw [repeated,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg h.le,Complex.norm_natCast]
  norm_num
  rw [div_lt_iff₀ (by positivity)] at hk
  linarith

theorem right_tail {r C : ℝ} (hr : 0 < r) (hu : r ≤ 1/2) (g : ℝ → ℂ)
    (hc : Continuous g) (hb : ∀ t ∈ Set.Icc r (1/2), ‖g t‖ ≤ C^2/t^8) :
    ‖∫ t in r..(1/2), g t‖ ≤ C^2/(7*r^7) := by
  have hi : IntervalIntegrable (fun t => C^2/t^8) volume r (1/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hu]
    apply continuousOn_const.div (continuousOn_id.pow 8)
    exact fun x hx => pow_ne_zero _ (hr.trans_le hx.1).ne'
  have hn : (0:ℝ) ∉ Set.uIcc r (1/2) := by
    rw [Set.uIcc_of_le hu]; exact fun hx => hr.not_le hx.1
  refine (intervalIntegral.norm_integral_le_integral_norm hu).trans
    ((intervalIntegral.integral_mono_on hu (hc.norm.intervalIntegrable _ _) hi hb).trans ?_)
  have he := integral_zpow (a:=r) (b:=1/2) (n:=-8) (Or.inr ⟨by norm_num,hn⟩)
  norm_num [zpow_neg,zpow_ofNat] at he
  simp_rw [div_eq_mul_inv (C^2)]
  rw [intervalIntegral.integral_const_mul,he]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [mul_inv]
  norm_num
  linarith

theorem two_tails {r C : ℝ} (hr : 0 < r) (hu : r ≤ 1/2) (g : ℝ → ℂ)
    (hc : Continuous g) (hz : ∀ t, |t| ≤ r → g t = 0)
    (hb : ∀ t, r ≤ |t| → |t| ≤ 1/2 → ‖g t‖ ≤ C^2/|t|^8) :
    ‖∫ t in (-(1/2):ℝ)..(1/2), g t‖ ≤ 2*(C^2/(7*r^7)) := by
  have hl := right_tail (C:=C) hr hu (fun t => g (-t)) (hc.comp continuous_neg)
    (fun t ht => by
      have he : |-t| = t := by rw [abs_neg,abs_of_pos (hr.trans_le ht.1)]
      simpa only [he] using hb (-t) (by rw [he]; exact ht.1) (by rw [he]; exact ht.2))
  rw [integral_comp_neg] at hl
  have hh := right_tail (C:=C) hr hu g hc (fun t ht => by
    have he := abs_of_pos (hr.trans_le ht.1)
    simpa [he] using hb t (by rw [he]; exact ht.1) (by rw [he]; exact ht.2))
  have he : (∫ t in -r..r, g t) = 0 := by
    refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℂ)) ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le (by linarith : -r ≤ r)]
    exact fun t ht => hz t (abs_le.mpr ht)
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable (-(1/2)) (-r))
    (hc.intervalIntegrable _ _), ← integral_add_adjacent_intervals (hc.intervalIntegrable (-r) r)
    (hc.intervalIntegrable _ _),he,zero_add,two_mul]
  exact (norm_add_le _ _).trans (add_le_add hl hh)

/-- A correction on one period. The fourth-order wave bound is used only away
    from zero on that period, never on the full real line. -/
theorem cut {r C : ℝ} (hr : 0 < r) (hu : r ≤ 1/2) (X : ℕ) (w : ℕ → ℝ)
    (η : ℝ → ℝ) (hc : Continuous η) (hz : ∀ t, |t| ≤ r → η t = 1)
    (ha : ∀ t, 0 ≤ η t ∧ η t ≤ 1)
    (hb : ∀ t, r ≤ |t| → |t| ≤ 1/2 → ‖wave X w t‖ ≤ C/|t|^4) :
    ‖(∫ t in (-(1/2):ℝ)..(1/2), (η t:ℂ)*main X w t) - (overlap X w:ℂ)‖ ≤
      2*(C^2/(7*r^7)) := by
  have hw := cont X w
  have ht : Continuous (fun t => (η t:ℂ)*main X w t) := (Complex.continuous_ofReal.comp hc).mul hw
  rw [← centered,← intervalIntegral.integral_sub (ht.intervalIntegrable _ _) (hw.intervalIntegrable _ _)]
  refine two_tails hr hu _ (ht.sub hw) ?_ ?_
  · intro t h
    simp [hz t h]
  · intro t h1 h2
    have h := ha t
    change ‖(η t:ℂ)*main X w t - main X w t‖ ≤ _
    rw [← sub_one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h.2)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [h.1])).trans ?_
    rw [main,norm_mul,norm_pow,RCLike.norm_conj,modulus,mul_one]
    simpa only [div_pow,← pow_mul] using pow_le_pow_left₀ (norm_nonneg _) (hb t h1 h2) 2

end

#print axioms cont
#print axioms period
#print axioms inversion
#print axioms centered
#print axioms repeated
#print axioms positive
#print axioms divergent
#print axioms right_tail
#print axioms two_tails
#print axioms cut
end GoldbachZfcReduction.Paper4Period
