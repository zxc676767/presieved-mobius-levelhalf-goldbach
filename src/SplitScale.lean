import ProductPoint
import Paper7Collar

set_option autoImplicit false
namespace GoldbachZfcReduction.SplitScale
noncomputable section
open Filter Real SquareScales CollarPower UniformTransfer

def t (X : ℕ) := √(log X)
def theta (X : ℕ) := (t X)⁻¹
def pivot (X : ℕ) := cut X (theta X)
def gap (X : ℕ) := exp (t X/2)
def edge (X : ℕ) := ⌊(X:ℝ)/(log X)^9⌋₊

theorem diverges : Tendsto t atTop atTop := by
  simp only [show t = fun X : ℕ => (log X)^(1/2:ℝ) by funext X; rw [t,sqrt_eq_rpow]]
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem basic : ∀ᶠ X : ℕ in atTop, 1 ≤ log X ∧ 0 < theta X ∧ theta X ≤ 1/6 := by
  filter_upwards [absorb 1,diverges.eventually (eventually_ge_atTop 6)] with X h ht
  have hp : 0 < t X := by linarith
  refine ⟨h.2.1,by unfold theta; positivity,?_⟩
  rw [theta,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) ht

theorem below {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, cut X ε ≤ pivot X := by
  filter_upwards [eventually_ge_atTop 1,diverges.eventually (eventually_ge_atTop ε⁻¹)]
    with X hx h
  have hv : theta X ≤ ε := by
    unfold theta
    exact inv_le_comm₀ (lt_of_lt_of_le (by positivity : 0 < ε⁻¹) h) he |>.mpr h
  exact Nat.floor_mono (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hx : (1:ℝ) ≤ X) (sub_le_sub_left hv _))

theorem saving (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, (log X)^A ≤ gap X := by
  have hu := ((isLittleO_log_rpow_rpow_atTop (1:ℝ)
    (by norm_num : (0:ℝ) < 1/2)).comp_tendsto
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).def
      (by positivity : 0 < 1/(2*(|A|+1)))
  filter_upwards [hu,basic] with X h ht
  have hl : 0 < log X := by linarith [ht.1]
  have hp := log_nonneg ht.1
  change ‖(log (log X))^(1:ℝ)‖ ≤ 1/(2*(|A|+1))*‖(log X)^(1/2:ℝ)‖ at h
  rw [rpow_one,← sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,
    abs_of_nonneg (sqrt_nonneg _),div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  rw [gap,t,← log_le_log_iff (by positivity) (by positivity),log_exp,log_rpow hl]
  linarith only [h,hp,mul_le_mul_of_nonneg_right (le_abs_self A) hp]

theorem size : ∀ᶠ X : ℕ in atTop, (pivot X:ℝ)*(gap X)^2 ≤ √X := by
  filter_upwards [basic,eventually_ge_atTop 1] with X h hx
  have hp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X from hx)
  have hl : 0 < log X := by linarith [h.1]
  have ht : 0 < t X := by unfold t; positivity
  have he : theta X * log X = t X := by
    have hs : (t X)^2 = log X := sq_sqrt hl.le
    rw [theta,← hs,sq,inv_mul_cancel_left₀ ht.ne']
  unfold pivot cut root
  apply (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (sq_nonneg _)).trans
  rw [Real.sqrt_eq_rpow,← log_le_log_iff (by unfold gap; positivity) (by positivity),
    log_mul (by positivity) (by unfold gap; positivity),log_rpow hp,log_rpow hp,
    gap,log_pow,log_exp]
  push_cast
  linarith

end

#print axioms diverges
#print axioms basic
#print axioms below
#print axioms saving
#print axioms size
end GoldbachZfcReduction.SplitScale
