import SplitScale

set_option autoImplicit false
namespace GoldbachZfcReduction.SplitCollar
noncomputable section
open Finset Filter Real UniformTransfer SplitScale Paper7Series
open CollarPower Paper7PrimeRows PowerLengths ProductPoint
open RoughLength (length lower)
open Paper7Point (evens)
open Asymptotics

theorem rowLength :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |length X (cut X ε)| ≤ X*(48*(ε+1/log X)) := by
  filter_upwards [geometry] with X h
  intro ε h0 h1
  let Y := cut X ε
  have hh : 0 ≤ length X Y := sum_nonneg fun p hp =>
    sub_nonneg.mpr (by exact_mod_cast (bounds hp).2.2.1.le)
  rw [abs_of_nonneg hh]
  apply le_trans _ ((scale_sum X Y).trans
    (mul_le_mul_of_nonneg_left (h ε h0 h1).2.2 (Nat.cast_nonneg X)))
  refine sum_le_sum fun p hp => ?_
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (lower hp))

theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |remainder 1 X ε| ≤ C*(ε+1/log X)*singular X*X := by
  obtain ⟨K,hk,hK⟩ := ProductPoint.compare (by norm_num : (0:ℝ) < 1)
  have hs : 0 ≤ CollarSift.K := by unfold CollarSift.K; positivity
  refine ⟨K+50+48*CollarSift.K,by positivity,?_⟩
  filter_upwards [hK,rowLength,CollarPower.upper,absorb 1] with X h hl hu hx
  intro he ε h0 h1
  have hp := Paper7Series.positive X
  have hp' := zero_le_one.trans hp
  have ht : 0 < log X := by linarith [hx.2.1]
  have hv : |DualMean.residual X ε| ≤
      (2+48*CollarSift.K)*(ε+1/log X)*singular X*X + X*(48*(ε+1/log X))*singular X := by
    unfold DualMean.residual
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (hu ε h0 h1).1,abs_mul,abs_of_nonneg hp']
    exact add_le_add (hu ε h0 h1).2 (mul_le_mul_of_nonneg_right (hl ε h0 h1) hp')
  have hm : scale X 1 ≤ (ε+1/log X)*singular X*X := by
    rw [scale,rpow_one,show (X:ℝ)/log X = 1/log X*X by ring]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left h0).trans
      (le_mul_of_one_le_right (by positivity) hp)) (Nat.cast_nonneg X)
  have ha := (h he ε h0 h1).trans (mul_le_mul_of_nonneg_left hm hk)
  rw [abs_sub_comm] at ha
  rw [← sub_add_cancel (remainder 1 X ε) (DualMean.residual X ε)]
  exact (abs_add_le _ _).trans ((add_le_add ha hv).trans (le_of_eq (by ring)))

theorem negligible {u : ℕ → ℝ}
    (hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ theta X) :
    (fun X => remainder 1 X (u X)) =o[evens] (fun X => (X:ℝ)) := by
  obtain ⟨C,hc,hC⟩ := uniform
  have hk : 0 < Paper7Collar.cost := by
    unfold Paper7Collar.cost
    have h : 0 < C2 := by linarith [Paper7Series.lower]
    positivity
  apply isLittleO_iff.mpr
  intro c hc'
  rw [evens,Filter.eventually_inf_principal]
  have hg := ((isLittleO_log_rpow_rpow_atTop (3:ℝ)
    (by norm_num : (0:ℝ) < 1/2)).comp_tendsto
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).def
      (by positivity : 0 < c/(2*C*Paper7Collar.cost))
  filter_upwards [basic,hu,hC,hg,Paper7Collar.growth] with X hx hv h hh hb
  intro he
  have hl : 0 < log X := by linarith [hx.1]
  have ht : 0 < t X := by unfold t; positivity
  have hp := log_nonneg hx.1
  have hs : t X ≤ log X := Real.sqrt_le_iff.mpr
    ⟨hl.le,le_self_pow₀ hx.1 (by decide : (2:ℕ) ≠ 0)⟩
  have hf : u X+1/log X ≤ 2/t X := by
    have hw := one_div_le_one_div_of_le ht hs
    rw [theta,← one_div] at hv
    exact (add_le_add hv.2 hw).trans (le_of_eq (by ring))
  change ‖(log (log X))^(3:ℝ)‖ ≤ c/(2*C*Paper7Collar.cost)*‖(log X)^(1/2:ℝ)‖ at hh
  rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast,← sqrt_eq_rpow,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (sqrt_nonneg _),div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast]
  apply (h he _ hv.1 (hv.2.trans hx.2.2)).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg X)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hf hc.le) hb
    (zero_le_one.trans (Paper7Series.positive X)) (by positivity)).trans
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ ht]
  unfold t
  linarith only [hh]

end

#print axioms rowLength
#print axioms uniform
#print axioms negligible
end GoldbachZfcReduction.SplitCollar
