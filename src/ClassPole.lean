import ClassCost

set_option autoImplicit false
namespace GoldbachZfcReduction.ClassPole
noncomputable section
open Complex intervalIntegral MeasureTheory PerronBox PerronMass ClassKernel

open scoped ComplexConjugate

theorem real_mass {u T : ℝ} (hu : 0 < u) (ht : 0 < T) : 1 ≤ (mass u T).re := by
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
  rw [mass,edge,sub_re,add_re,I_mul_re,sub_im]
  linarith
theorem mirror {u : ℝ} (hu : 0 < u) (y : ℝ) :
    (V (ker y) u T).re = 2 * ∫ t in (0)..T, (ker y (pt u t)).re := by
  have he : ∀ t : ℝ, (ker y (pt u (-t))).re = (ker y (pt u t)).re := by
    intro t
    rw [← conj_re (ker y (pt u t))]
    simp [ker,pt,← Complex.exp_conj]
  have hc := cv hu.ne' y
  rw [V,← reCLM_apply,← reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  simp only [reCLM_apply]
  have hi := (Complex.continuous_re.comp hc).intervalIntegrable (μ:=volume)
  simp only [Function.comp_def] at hi
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-T) 0) (hi 0 T)]
  have hneg := intervalIntegral.integral_comp_neg (a:=0) (b:=T)
    (fun t : ℝ => (ker y (pt u t)).re)
  simp only [he,neg_zero] at hneg
  rw [hneg,two_mul]

theorem lower {y u : ℝ} (hy : 30 ≤ y) (hu : 0 < u) (he : u*y = 1) :
    1/4 ≤ ∫ t in (0)..T, (ker y (pt u t)).re := by
  have ht := ClassKernel.size.1
  have hp : 0 < T := by linarith
  have hs : 2*u ≤ T := by nlinarith
  have hh := PerronEdges.kernel hu hs y
  rw [if_pos (by linarith : 0 ≤ y),_root_.abs_of_pos (by linarith : 0 < y),he] at hh
  have hd : ‖V (ker y) u T - mass u T‖ ≤ 1/2 := by
    nlinarith only [hh,Real.exp_one_lt_d9,show 120 ≤ T*y by nlinarith,
      mul_le_mul_of_nonneg_right (show 120 ≤ T*y by nlinarith) (norm_nonneg (V (ker y) u T-mass u T)),
      norm_nonneg (V (ker y) u T - mass u T)]
  have hl := (abs_le.mp ((abs_re_le_abs _).trans hd)).1
  rw [sub_re,mirror hu] at hl
  linarith [real_mass hu hp]

end

#print axioms real_mass
#print axioms mirror
#print axioms lower
end GoldbachZfcReduction.ClassPole
