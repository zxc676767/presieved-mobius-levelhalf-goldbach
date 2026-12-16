import PerronBox

set_option autoImplicit false
namespace GoldbachZfcReduction.PerronMass
noncomputable section
open Complex intervalIntegral MeasureTheory PerronBox

theorem vre {x T : ℝ} (hx : x ≠ 0) :
    (V (ker 0) x T).re = ∫ t in -T..T, x / (x*x+t*t) := by
  unfold V
  rw [← reCLM_apply,← reCLM.intervalIntegral_comp_comm ((cv hx 0).intervalIntegrable _ _)]
  simp [ker,pt,inv_re,normSq_apply]

theorem him {a u t : ℝ} (ht : t ≠ 0) :
    (H (ker 0) a u t).im = ∫ x in a..u, -t / (x*x+t*t) := by
  unfold H
  rw [← imCLM_apply,← imCLM.intervalIntegral_comp_comm ((ch ht 0).intervalIntegrable _ _)]
  simp [ker,pt,inv_im,normSq_apply]

theorem lower {u T : ℝ} (hu : 0 < u) (ht : 0 < T) : 1 ≤ ‖mass u T‖ := by
  have hv : 0 ≤ (V (ker 0) u T).re := by
    rw [vre hu.ne']
    exact intervalIntegral.integral_nonneg (by linarith) fun t _ =>
      div_nonneg hu.le (by nlinarith [sq_nonneg t])
  have hh : 0 ≤ (H (ker 0) (-T) u (-T)).im := by
    rw [him (neg_ne_zero.mpr ht.ne')]
    exact intervalIntegral.integral_nonneg (by linarith) fun t _ =>
      div_nonneg (by linarith) (by nlinarith [sq_nonneg t])
  have hi : (H (ker 0) (-T) u T).im ≤ 0 := by
    rw [him ht.ne']
    rw [← neg_nonneg,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t _
    rw [← neg_div,neg_neg]
    exact div_nonneg ht.le (by nlinarith [sq_nonneg t])
  have hl : (V (ker 0) (-T) T).re ≤ -1 := by
    rw [vre (neg_ne_zero.mpr ht.ne')]
    have hc : Continuous (fun t : ℝ => -T / (-T * -T + t * t)) :=
      continuous_const.div (by fun_prop) fun t => by nlinarith [sq_nonneg t]
    refine (integral_mono_on (g:=fun _ => -1/(2*T)) (by linarith)
      (hc.intervalIntegrable _ _) intervalIntegrable_const ?_).trans ?_
    · intro t ht'
      rw [div_le_div_iff₀ (by nlinarith [sq_nonneg t]) (by positivity)]
      nlinarith [ht'.1,ht'.2]
    rw [intervalIntegral.integral_const,smul_eq_mul]
    exact le_of_eq (by field_simp; ring)
  apply le_trans _ ((le_abs_self _).trans (abs_re_le_abs (mass u T)))
  rw [mass,edge,sub_re,add_re,I_mul_re,sub_im]
  linarith

end

#print axioms vre
#print axioms him
#print axioms lower
end GoldbachZfcReduction.PerronMass
