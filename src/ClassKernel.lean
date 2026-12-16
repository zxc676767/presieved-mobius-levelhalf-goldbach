import PsiFromMobius
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

set_option autoImplicit false
namespace GoldbachZfcReduction.ClassKernel
noncomputable section
open Real intervalIntegral MeasureTheory

def T : ℝ := 2 * π
def W (t : ℝ) := T - t + sin t
def K (b : ℝ) := ∫ t in (0)..T, W t * cos (b*t)

theorem size : 4 ≤ T ∧ T ≤ 8 := by
  unfold T
  constructor <;> linarith [two_le_pi,pi_le_four]

theorem wc : Continuous W := by unfold W; fun_prop

theorem weight {t : ℝ} (ht : t ∈ Set.Icc 0 T) : |W t| ≤ 9 := by
  unfold W
  obtain ⟨h1,h2⟩ := ht
  obtain ⟨h3,h4⟩ := size
  exact abs_le.mpr ⟨by linarith [neg_one_le_sin t],by linarith [sin_le_one t]⟩

theorem upper (b : ℝ) : K b ≤ 72 := by
  have hp : 0 ≤ T := by linarith [size.1]
  have hc : Continuous (fun t => W t * cos (b*t)) := wc.mul (by fun_prop)
  refine (intervalIntegral.integral_mono_on (g:=fun _ => 9) hp (hc.intervalIntegrable _ _)
    intervalIntegrable_const ?_).trans ?_
  · intro t ht
    apply (le_abs_self _).trans
    rw [abs_mul]
    simpa using mul_le_mul (weight ht) (abs_cos_le_one (b*t)) (abs_nonneg _) (by norm_num)
  rw [intervalIntegral.integral_const,smul_eq_mul]
  linarith [size.2]

def P (b t : ℝ) := (1-b^2)*(b*(T-t)*sin (b*t) - cos (b*t)) +
  b^2*(-cos t*cos (b*t) - b*sin t*sin (b*t))

theorem primitive (b t : ℝ) : HasDerivAt (P b) (b^2*(1-b^2)*(W t * cos (b*t))) t := by
  have h := (hasDerivAt_id' t).const_mul b
  have hs := (hasDerivAt_sin _).comp t h
  have hc := (hasDerivAt_cos _).comp t h
  have hv := ((((((hasDerivAt_id' t).const_sub T).const_mul b).mul hs).sub hc).const_mul
    (1-b^2)).add (((((hasDerivAt_cos t).neg).mul hc).sub
      (((hasDerivAt_sin t).const_mul b).mul hs)).const_mul (b^2))
  convert hv using 1
  unfold W
  simp only [Function.comp_apply]
  ring

theorem transform (b : ℝ) : b^2*(1-b^2)*K b = 1 - cos (b*T) := by
  unfold K
  rw [← intervalIntegral.integral_const_mul]
  have hc : Continuous (fun t => b^2*(1-b^2)*(W t*cos (b*t))) :=
    continuous_const.mul (wc.mul (by fun_prop))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=P b) (fun t _ => primitive b t)
    (hc.intervalIntegrable _ _)]
  unfold P T
  simp only [cos_two_pi,sin_two_pi,mul_zero,sin_zero,cos_zero]
  ring

theorem outside {b : ℝ} (h : 1 < |b|) : K b ≤ 0 := by
  have hn : 1 < b^2 := by nlinarith [sq_abs b]
  have hp : 0 ≤ b^2*(1-b^2)*K b := by rw [transform]; exact sub_nonneg.mpr (cos_le_one _)
  exact nonpos_of_mul_nonneg_right hp (mul_neg_of_pos_of_neg (by linarith) (by linarith))

end

#print axioms size
#print axioms wc
#print axioms weight
#print axioms upper
#print axioms primitive
#print axioms transform
#print axioms outside
end GoldbachZfcReduction.ClassKernel
