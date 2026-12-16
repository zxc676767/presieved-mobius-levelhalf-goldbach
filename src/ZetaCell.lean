import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
namespace GoldbachZfcReduction.ZetaCell
noncomputable section
open Finset Filter MeasureTheory intervalIntegral

def part (s : ℂ) (n : ℕ) := ∑ k ∈ Icc 1 n, (k:ℂ)^(-s)
def primitive (s : ℂ) (n : ℕ) := (n:ℂ)^(-s+1) / (-s+1)

theorem kernel_deriv {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun y : ℝ => (y:ℂ)^(-s)) ((-s)*(x:ℂ)^(-s-1)) x := by
  simpa only [mul_one] using ((hasDerivAt_id' (x:ℂ)).cpow_const (c:=-s)
    (Complex.ofReal_mem_slitPlane.mpr hx)).comp_ofReal

theorem slope {s : ℂ} (hs : 1 < s.re) {n x : ℝ} (hn : 1 ≤ n) (hx : n ≤ x) :
    ‖(-s)*(x:ℂ)^(-s-1)‖ ≤ ‖s‖ / n^2 := by
  have hx1 := hn.trans hx
  rw [norm_mul,norm_neg,div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  change Complex.abs _ ≤ _
  rw [Complex.abs_cpow_eq_rpow_re_of_pos (by linarith : 0 < x)]
  refine (Real.rpow_le_rpow_of_exponent_le hx1
    (show (-s-1).re ≤ -(2:ℝ) by rw [Complex.sub_re,Complex.neg_re,Complex.one_re]; linarith)).trans ?_
  rw [Real.rpow_neg (by linarith : 0 ≤ x),Real.rpow_two]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) hx 2)

theorem point {s : ℂ} (hs : 1 < s.re) {n : ℝ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc n (n+1)) :
    ‖((n:ℂ)+1)^(-s) - (x:ℂ)^(-s)‖ ≤ ‖s‖/n^2 := by
  let f := fun y : ℝ => (y:ℂ)^(-s)
  have hd : ∀ y ∈ Set.Icc n (n+1), HasDerivAt f ((-s)*(y:ℂ)^(-s-1)) y :=
    fun y hy => kernel_deriv ((zero_lt_one.trans_le hn).trans_le hy.1) _
  have hu := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hd y hy).differentiableAt)
    (fun y hy => by rw [(hd y hy).deriv]; exact slope hs hn hy.1)
    (convex_Icc n (n+1)) hx (Set.right_mem_Icc.mpr (by linarith))
  simp only [f,Complex.ofReal_add,Complex.ofReal_one] at hu
  exact hu.trans (mul_le_of_le_one_right (by positivity)
    (by rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith [hx.1,hx.2]))

theorem cell {s : ℂ} (hs : 1 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖((n+1:ℕ):ℂ)^(-s) - (primitive s (n+1) - primitive s n)‖ ≤ ‖s‖/(n:ℝ)^2 := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu : (n:ℝ) ≤ n+1 := by linarith
  have hi : IntervalIntegrable (fun x : ℝ => (x:ℂ)^(-s)) volume (n:ℝ) (n+1) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hu]
    exact fun x hx => (kernel_deriv (by linarith [hx.1] : 0 < x) s).continuousAt.continuousWithinAt
  have hz : -s ≠ -1 := by
    intro h
    rw [neg_inj.mp h,Complex.one_re] at hs
    exact (lt_irrefl _ hs)
  have he := integral_cpow (r:=-s) (a:=(n:ℝ)) (b:=n+1) (Or.inr ⟨hz,by
    rw [Set.uIcc_of_le hu]; exact fun hx => by linarith [hx.1]⟩)
  have hb : ‖∫ x in (n:ℝ)..n+1, ((n:ℂ)+1)^(-s)-(x:ℂ)^(-s)‖ ≤
      (‖s‖/(n:ℝ)^2)*|(n:ℝ)+1-n| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [Set.uIoc_of_le hu]
    exact fun x hx => point hs h1 (Set.Ioc_subset_Icc_self hx)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const,he,add_sub_cancel_left,one_smul,abs_one,mul_one,sub_div] at hb
  simpa only [primitive,Nat.cast_add,Nat.cast_one,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_natCast] using hb

theorem telescoping {s : ℂ} (hs : 1 < s.re) {N : ℕ} (hN : 1 ≤ N)
    {m : ℕ} (hm : N ≤ m) :
    ‖part s m - part s N - (primitive s m - primitive s N)‖ ≤
      2*‖s‖/(N:ℝ) - 2*‖s‖/(m:ℝ) := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hp : (1:ℝ) ≤ m := by exact_mod_cast hN.trans hm
    have h0 : 0 < (m:ℝ) := by linarith
    have hd : part s (m+1) = part s m + ((m+1:ℕ):ℂ)^(-s) :=
      sum_Icc_succ_top (by omega) _
    rw [hd,show part s m + ((m+1:ℕ):ℂ)^(-s) - part s N -
        (primitive s (m+1) - primitive s N) =
        part s m - part s N - (primitive s m - primitive s N) +
        (((m+1:ℕ):ℂ)^(-s) - (primitive s (m+1)-primitive s m)) by ring]
    refine (norm_add_le _ _).trans ((add_le_add ih (cell hs (hN.trans hm))).trans ?_)
    rw [Nat.cast_succ]
    have he : ‖s‖/(m:ℝ)^2 ≤ 2*‖s‖/m - 2*‖s‖/((m:ℝ)+1) := by
      rw [show 2*‖s‖/m - 2*‖s‖/((m:ℝ)+1) = 2*‖s‖/((m:ℝ)*(m+1)) by field_simp; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_nonneg (mul_nonneg (norm_nonneg s) h0.le) (sub_nonneg.mpr hp)]
    linarith

end

#print axioms kernel_deriv
#print axioms slope
#print axioms point
#print axioms cell
#print axioms telescoping
end GoldbachZfcReduction.ZetaCell
