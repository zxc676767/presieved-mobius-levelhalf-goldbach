import ClassBoundary

set_option autoImplicit false
namespace GoldbachZfcReduction.ClassDecay
noncomputable section
open Complex intervalIntegral MeasureTheory Filter Finset PerronBox ClassKernel ArithmeticFunction.vonMangoldt ClassBoundary

variable {q : ℕ} (a : ZMod q) [NeZero q]

def osc (u y : ℝ) := ∫ t in (0)..T, phase y t * residual a u t

theorem small : Tendsto (fun y : ℝ => osc a y⁻¹ y) atTop (nhds 0) := by
  let F (y t : ℝ) := phase y t * (residual a y⁻¹ t - residual a 0 t)
  have hp : 0 ≤ T := by linarith [size.1]
  have hm (y t : ℝ) : ‖F y t‖ = ‖residual a y⁻¹ t - residual a 0 t‖ := by
    unfold F
    rw [norm_mul,phase,Complex.norm_exp_ofReal_mul_I,one_mul]
  obtain ⟨B,hB⟩ := bounded a
  have hi : Tendsto (fun y => ∫ t in (0)..T, F y t) atTop
      (nhds (∫ _t in (0)..T, (0:ℂ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B+B)
    · filter_upwards [eventually_gt_atTop 0] with y hy
      have hf : Continuous (phase y) := by unfold phase; fun_prop
      exact (hf.measurable.mul ((measurable a (inv_pos.mpr hy).le).sub
        (measurable a le_rfl))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with y hy
      refine Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le hp] at ht
      rw [hm]
      exact (norm_sub_le _ _).trans (add_le_add
        (hB _ ⟨by positivity,inv_le_one_of_one_le₀ hy⟩ t ht) (hB _ ⟨le_rfl,zero_le_one⟩ t ht))
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le hp] at ht
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp_rw [hm]
      simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp (point a ht.1)
  rw [intervalIntegral.integral_zero] at hi
  have h0 := ClassBoundary.oscillation (residual a 0)
  have hs := hi.add h0
  rw [add_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with y hy
  have hf : Continuous (phase y) := by unfold phase; fun_prop
  have hme : Measurable (fun t => phase y t * residual a 0 t) :=
    hf.measurable.mul (measurable a le_rfl)
  have hI : IntervalIntegrable (fun t => phase y t * residual a 0 t) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp]
    apply ((integrableOn_const (C:=B)).mpr (Or.inr measure_Ioc_lt_top)).mono' hme.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul,phase,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact hB _ ⟨le_rfl,zero_le_one⟩ t ht
  have hJ := (hf.mul (regular a (inv_pos.mpr (show 0 < y by linarith)))).intervalIntegrable
    (μ:=volume) 0 T
  unfold F osc
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub hJ hI,sub_add_cancel]

end

#print axioms small
end GoldbachZfcReduction.ClassDecay
