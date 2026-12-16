import ClassCost

set_option autoImplicit false
namespace GoldbachZfcReduction.ClassBoundary
noncomputable section
open Complex intervalIntegral MeasureTheory Filter Finset PerronBox ClassKernel ArithmeticFunction.vonMangoldt

def phase (y t : ℝ) := exp (↑(t*y) * I)

set_option maxHeartbeats 600000 in
theorem oscillation (f : ℝ → ℂ) :
    Tendsto (fun y => ∫ t in (0)..T, phase y t * f t) atTop (nhds 0) := by
  have hp : 0 < T := by linarith [size.1]
  have h : Tendsto (fun y : ℝ => -(y/T)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hp)).mono_right atBot_le_cocompact
  have hv := (Real.tendsto_integral_exp_smul_cocompact ((Set.Ioc 0 T).indicator f)).comp h
  have he (y : ℝ) : (∫ t : ℝ, Real.fourierChar (-(t * -(y/T))) •
      (Set.Ioc 0 T).indicator f t) = ∫ t in (0)..T, phase y t * f t := by
    rw [intervalIntegral.integral_of_le hp.le,← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    change Real.fourierChar (-(t * -(y/T))) • (Set.Ioc 0 T).indicator f t =
      (Set.Ioc 0 T).indicator (fun x => phase y x * f x) t
    rw [Circle.smul_def,smul_eq_mul,Real.fourierChar_apply]
    rw [show 2 * Real.pi * -(t * -(y / T)) = t*y by
      change T * -(t * -(y / T)) = t*y
      field_simp]
    by_cases ht : t ∈ Set.Ioc 0 T
    · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht]; rfl
    · rw [Set.indicator_of_not_mem ht,Set.indicator_of_not_mem ht,mul_zero]
  exact Tendsto.congr' (Eventually.of_forall he) hv

variable {q : ℕ} (a : ZMod q) [NeZero q]

def p (q : ℕ) := (q.totient:ℝ)⁻¹

def aux (u t : ℝ) := LFunctionResidueClassAux a (1 + pt u t)

def residual (u t : ℝ) : ℂ :=
  W t * aux a u t + ↑(Real.sin t-t) * (p q:ℂ) / pt u t

theorem ext_cont : Continuous (fun x : ℝ × ℝ => aux a (max x.1 0) x.2) := by
  apply (continuousOn_LFunctionResidueClassAux a).comp_continuous
    (f:=fun x : ℝ × ℝ => 1 + pt (max x.1 0) x.2) (by unfold pt; fun_prop)
  intro x
  simp [pt]

theorem slice {u : ℝ} (hu : 0 ≤ u) : Continuous (aux a u) := by
  simpa only [Function.comp_def,max_eq_left hu] using
    (ext_cont a).comp (show Continuous (fun t : ℝ => (u,t)) by fun_prop)

theorem measurable {u : ℝ} (hu : 0 ≤ u) : Measurable (residual a u) := by
  unfold residual
  have hc := slice a hu
  have hw := wc
  unfold pt
  fun_prop

theorem regular {u : ℝ} (hu : 0 < u) : Continuous (residual a u) := by
  unfold residual
  have hc := slice a hu.le
  have hw := wc
  refine Continuous.add (by fun_prop) (Continuous.div (by fun_prop)
    (by unfold pt; fun_prop) (fun _ => nz (Or.inl hu.ne')))

theorem bounded :
    ∃ B : ℝ, ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Ioc (0:ℝ) T, ‖residual a u t‖ ≤ B := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((ext_cont a).continuousOn (s:=Set.Icc 0 1 ×ˢ Set.Icc 0 T))
  refine ⟨9*C + 2*p q,?_⟩
  intro u hu t ht
  have hh := hC (u,t) ⟨hu,ht.1.le,ht.2⟩
  simp only [max_eq_left hu.1] at hh
  unfold residual
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (ClassKernel.weight ⟨ht.1.le,ht.2⟩) hh (norm_nonneg _) (by norm_num)
  have hp : 0 ≤ p q := by unfold p; positivity
  have hn : |t| ≤ ‖pt u t‖ := by simpa [pt] using abs_im_le_abs (pt u t)
  rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,_root_.abs_of_nonneg hp,div_le_iff₀ (norm_pos_iff.mpr (nz (Or.inr ht.1.ne')))]
  have hs := (abs_sub (Real.sin t) t).trans (add_le_add Real.abs_sin_le_abs le_rfl)
  nlinarith only [mul_le_mul_of_nonneg_right hs hp,mul_le_mul_of_nonneg_right hn hp]

theorem point {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y : ℝ => residual a y⁻¹ t) atTop (nhds (residual a 0 t)) := by
  have hd : Tendsto (fun y : ℝ => aux a y⁻¹ t) atTop (nhds (aux a 0 t)) := by
    have hv := (ext_cont a).continuousAt.tendsto.comp
      ((tendsto_inv_atTop_zero (𝕜:=ℝ)).prod_mk_nhds (tendsto_const_nhds (x:=t)))
    simp only [Function.comp_def,max_self] at hv
    apply hv.congr'
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [sup_eq_left.mpr (inv_pos.mpr hy).le]
  have hz : Tendsto (fun y : ℝ => pt y⁻¹ t) atTop (nhds (pt 0 t)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero).add
      tendsto_const_nhds
  exact (hd.const_mul _).add (tendsto_const_nhds.div hz (nz (Or.inr ht.ne')))

end

#print axioms oscillation
#print axioms ext_cont
#print axioms slice
#print axioms measurable
#print axioms regular
#print axioms bounded
#print axioms point
end GoldbachZfcReduction.ClassBoundary
