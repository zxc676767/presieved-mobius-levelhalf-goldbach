import ClassKernel

set_option autoImplicit false
namespace GoldbachZfcReduction.ClassInversion
noncomputable section
open Complex intervalIntegral MeasureTheory Filter Finset PerronBox ClassKernel ArithmeticFunction.vonMangoldt

variable {q : ℕ} (a : ZMod q)

def coeff (u y : ℝ) (n : ℕ) := residueClass a n / (n:ℝ) * Real.exp (u * (y - Real.log n))

def wave (u y t : ℝ) (n : ℕ) : ℂ :=
  coeff a u y n * exp (↑((y - Real.log n)*t) * I)

def packet (u y t : ℝ) : ℂ :=
  exp (pt u t * y) * LSeries (fun n => (residueClass a n:ℂ)) (1 + pt u t)

theorem signal {u : ℝ} (hu : 0 < u) (y t : ℝ) :
    HasSum (wave a u y t) (packet a u y t) := by
  have hx : 1 < (1+pt u t).re := by simp [pt,hu]
  have hs : LSeriesSummable (fun n => (residueClass a n:ℂ)) (1 + pt u t) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re <|
      (abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx)
  refine (hs.hasSum.mul_left (exp (pt u t * y))).congr_fun ?_
  intro n
  unfold wave coeff
  by_cases hn : n = 0
  · simp [hn,LSeries.term]
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term,if_neg hn,Complex.cpow_add _ _ hp,Complex.cpow_one,
    Complex.cpow_def_of_ne_zero hp,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_log (Nat.cast_nonneg n),Complex.ofReal_natCast,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_log (Nat.cast_nonneg n),Complex.ofReal_natCast]
  rw [mul_assoc ((residueClass a n:ℂ)/n),← Complex.exp_add,
    show (u:ℂ)*(y-Complex.log n) + (y-Complex.log n)*t*I =
      pt u t*y - Complex.log n*(1*pt u t) by unfold pt; ring,one_mul, Complex.exp_sub]
  ring

theorem positive (u y : ℝ) (n : ℕ) : 0 ≤ coeff a u y n :=
  mul_nonneg (div_nonneg (residueClass_nonneg a n) (Nat.cast_nonneg _)) (Real.exp_pos _).le

def integral (u y : ℝ) := ∫ t in (0)..T, W t * (packet a u y t).re

theorem expansion {u : ℝ} (hu : 0 < u) (y : ℝ) :
    HasSum (fun n => coeff a u y n * K (y-Real.log n)) (integral a u y) := by
  let f : ℕ → C(ℝ,ℝ) := fun n => ⟨fun t =>
    coeff a u y n * (W t * Real.cos ((y-Real.log n)*t)),
    continuous_const.mul (wc.mul (by fun_prop))⟩
  have he (n : ℕ) (t : ℝ) : f n t = W t * (wave a u y t n).re := by
    simp only [f,ContinuousMap.coe_mk,wave,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,exp_ofReal_mul_I_re]
    ring
  have hs : Summable (coeff a u y) := by
    simpa only [wave,mul_zero,zero_mul,ofReal_zero,Complex.exp_zero,mul_one,ofReal_re] using
      (Complex.hasSum_re (signal a hu y 0)).summable
  letI : CompactSpace (Set.uIcc (0:ℝ) T) := isCompact_iff_compactSpace.mp isCompact_uIcc
  have hsum : Summable fun n => ‖ContinuousMap.restrict (Set.uIcc 0 T) (f n)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hs.mul_right 9)
    intro n
    have hn := positive a u y n
    refine (ContinuousMap.norm_le _ (by positivity : 0 ≤ coeff a u y n * 9)).mpr fun t => ?_
    have ht : (t:ℝ) ∈ Set.Icc 0 T := by
      simpa only [Set.uIcc_of_le (by linarith [size.1] : 0 ≤ T)] using t.property
    change ‖coeff a u y n * (W t * Real.cos _)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,_root_.abs_of_nonneg hn,abs_mul]
    apply mul_le_mul_of_nonneg_left _ hn
    simpa using mul_le_mul (ClassKernel.weight ht) (Real.abs_cos_le_one ((y-Real.log n)*t))
      (abs_nonneg _) (by norm_num)
  have hv := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a:=0) (b:=T) (f:=f) hsum
  have hpt (t : ℝ) : ∑' n, f n t = W t * (packet a u y t).re := by
    simp_rw [he]
    exact ((Complex.hasSum_re (signal a hu y t)).mul_left _).tsum_eq
  simp_rw [hpt] at hv
  refine hv.congr_fun fun n => ?_
  symm
  exact intervalIntegral.integral_const_mul (coeff a u y n) (fun t => W t * Real.cos ((y-Real.log n)*t))

end

#print axioms signal
#print axioms positive
#print axioms expansion
end GoldbachZfcReduction.ClassInversion
