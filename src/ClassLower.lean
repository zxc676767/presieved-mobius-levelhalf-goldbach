import ClassDecay
import ClassPole

set_option autoImplicit false
namespace GoldbachZfcReduction.ClassLower
noncomputable section
open Complex intervalIntegral MeasureTheory Filter Finset PerronBox ClassKernel ArithmeticFunction.vonMangoldt ClassBoundary ClassDecay ClassInversion

variable {q : ℕ} (a : ZMod q) [NeZero q]

theorem expansion (ha : IsUnit a) {u y : ℝ} (hu : 0 < u) (he : u*y = 1) (t : ℝ) :
    (W t:ℂ) * packet a u y t =
    (Real.exp 1:ℂ) * (phase y t * residual a u t) + (↑(T*p q):ℂ) * ker y (pt u t) := by
  have h : aux a u t = LSeries (fun n => (residueClass a n:ℂ)) (1 + pt u t) -
      (p q:ℂ) / pt u t := by
    have hv := eqOn_LFunctionResidueClassAux ha
      (show 1 + pt u t ∈ {s : ℂ | 1 < s.re} by simp [pt,hu])
    simpa only [aux,p,add_sub_cancel_left,ofReal_inv,ofReal_natCast] using hv
  have hx : exp (pt u t * y) = ↑(Real.exp 1) * phase y t := by
    rw [phase,ofReal_exp,← Complex.exp_add]
    congr 1
    rw [← he,pt,ofReal_mul,ofReal_mul]
    ring
  rw [packet,ClassBoundary.residual,h,PerronBox.ker,hx,ofReal_mul,ofReal_sub]
  unfold W
  push_cast
  ring

theorem evaluate (ha : IsUnit a) {u y : ℝ} (hu : 0 < u) (he : u*y = 1) :
    ClassInversion.integral a u y = Real.exp 1 * (osc a u y).re +
      T*p q * ∫ t in (0)..T, (ker y (pt u t)).re := by
  have hf : Continuous (phase y) := by unfold phase; fun_prop
  have hc := hf.mul (regular a hu)
  have hi := hc.intervalIntegrable (μ:=volume) 0 T
  have hj := cv hu.ne' y
  have hr : ∀ t : ℝ, W t * (packet a u y t).re =
      Real.exp 1 * (phase y t * residual a u t).re + T*p q * (ker y (pt u t)).re := by
    intro t
    have hh := congrArg Complex.re (expansion a ha hu he t)
    simpa only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using hh
  unfold ClassInversion.integral osc
  simp_rw [hr]
  rw [← reCLM_apply,← reCLM.intervalIntegral_comp_comm hi]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · rfl
  · exact (continuous_const.mul (Complex.continuous_re.comp hc)).intervalIntegrable _ _
  · exact (continuous_const.mul (Complex.continuous_re.comp hj)).intervalIntegrable _ _

theorem lower (ha : IsUnit a) :
    ∀ᶠ y : ℝ in atTop, p q / 2 ≤ ClassInversion.integral a y⁻¹ y := by
  have hq : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hp : 0 < p q := by unfold p; positivity
  have hz := (ClassDecay.small a).norm.eventually (gt_mem_nhds
    (by rw [norm_zero]; positivity : ‖(0:ℂ)‖ < p q/6))
  filter_upwards [hz,eventually_ge_atTop 30] with y hy hv
  have h0 : 0 < y := by linarith
  have hu := inv_pos.mpr h0
  have he := inv_mul_cancel₀ h0.ne'
  rw [evaluate a ha hu he]
  have ht := ClassPole.lower hv hu he
  have hk := mul_le_mul (ClassKernel.size.1) ht (by norm_num)
    (show 0 ≤ T by linarith [ClassKernel.size.1])
  have hr := (abs_le.mp ((abs_re_le_abs _).trans (le_of_lt hy))).1
  have hE : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  linarith only [mul_le_mul_of_nonneg_left hk hp.le,
    mul_le_mul_of_nonneg_left hr (Real.exp_pos 1).le,mul_le_mul_of_nonneg_right hE hp.le]

theorem progression (ha : IsUnit a) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ) / (3888*q.totient) ≤ ClassCost.subtotal a N := by
  have hy : Tendsto (fun N : ℕ => Real.log N - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (b+1))] with N hN
    exact le_sub_iff_add_le.mpr hN
  filter_upwards [hy.eventually (lower a ha),hy.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with N hl h0 hN
  have ht := ClassCost.cost a (inv_pos.mpr h0) (inv_mul_cancel₀ h0.ne') hN rfl
  have hc := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N)).trans ht
  unfold p at hc
  rw [div_eq_mul_inv,mul_inv]
  linarith only [hc]

end

#print axioms expansion
#print axioms evaluate
#print axioms lower
#print axioms progression
end GoldbachZfcReduction.ClassLower
