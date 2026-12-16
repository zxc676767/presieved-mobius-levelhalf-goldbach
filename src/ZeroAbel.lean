import ZetaApprox
import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option autoImplicit false
namespace GoldbachZfcReduction.ZeroAbel
noncomputable section
open Finset Filter

def p (n : ℕ) := ((↑(n+1:ℕ)):ℝ)^(-(9/8):ℝ)
def K := ∑' n : ℕ, p n
def U := {s : ℂ | 1/8 < s.re}
def diff (n : ℕ) (s : ℂ) := (↑(n+1:ℕ):ℂ)^(-s) - (↑(n+2:ℕ):ℂ)^(-s)
def term (A : ℕ → ℂ) (n : ℕ) (s : ℂ) := A (n+1) * diff n s
def series (A : ℕ → ℂ) (s : ℂ) := ∑' n : ℕ, term A n s

variable {A : ℕ → ℂ} {B : ℝ} {s : ℂ}

theorem p_sum : Summable p := (summable_nat_add_iff 1).mpr
  (Real.summable_nat_rpow.mpr (by norm_num : -(9/8:ℝ) < -1))

theorem p_nonneg (n : ℕ) : 0 ≤ p n := by unfold p; positivity

theorem openU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re

theorem estimate (n : ℕ) (hs : s ∈ U) : ‖diff n s‖ ≤ ‖s‖ * p n := by
  let a : ℝ := (↑(n+1:ℕ):ℝ)
  have ha : 1 ≤ a := by unfold a; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp := zero_lt_one.trans_le ha
  let f := fun y : ℝ => (y:ℂ)^(-s)
  have hd : ∀ y ∈ Set.Icc a (a+1), HasDerivAt f ((-s)*(y:ℂ)^(-s-1)) y :=
    fun y hy => ZetaCell.kernel_deriv (hp.trans_le hy.1) _
  have hl (y : ℝ) (hy : y ∈ Set.Icc a (a+1)) : ‖deriv f y‖ ≤ ‖s‖ * p n := by
    rw [(hd y hy).deriv,norm_mul,norm_neg]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Complex.norm_eq_abs,Complex.abs_cpow_eq_rpow_re_of_pos (hp.trans_le hy.1)]
    change 1/8 < s.re at hs
    apply le_trans (Real.rpow_le_rpow_of_exponent_le (ha.trans hy.1)
      (show (-s-1).re ≤ -(9/8:ℝ) by rw [Complex.sub_re,Complex.neg_re,Complex.one_re]; linarith))
    exact Real.rpow_le_rpow_of_nonpos hp hy.1 (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hd y hy).differentiableAt) hl (convex_Icc a (a+1))
    (Set.right_mem_Icc.mpr (by linarith)) (Set.left_mem_Icc.mpr (by linarith))
  rw [show a-(a+1) = -1 by ring,norm_neg,norm_one,mul_one] at h
  simpa only [f,a,Complex.ofReal_natCast,Complex.ofReal_add,Complex.ofReal_one,diff,
    show (↑(n+2:ℕ):ℂ) = (↑(n+1:ℕ):ℂ)+1 by push_cast; ring] using h

theorem bound (hA : ∀ n, ‖A n‖ ≤ B) (hs : s ∈ U) (n : ℕ) :
    ‖term A n s‖ ≤ B*‖s‖ * p n := by
  rw [term,norm_mul,mul_assoc]
  exact mul_le_mul (hA _) (estimate _ hs) (norm_nonneg _) ((norm_nonneg _).trans (hA 0))

theorem summable (hA : ∀ n, ‖A n‖ ≤ B) (hs : s ∈ U) :
    Summable (fun n => term A n s) :=
  .of_norm_bounded _ (p_sum.mul_left (B*‖s‖)) (bound hA hs)

theorem size (hA : ∀ n, ‖A n‖ ≤ B) (hs : s ∈ U) : ‖series A s‖ ≤ B*‖s‖*K := by
  rw [K,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (summable hA hs).norm).trans
    (tsum_le_tsum (bound hA hs) (summable hA hs).norm (p_sum.mul_left _))

theorem analytic (hA : ∀ n, ‖A n‖ ≤ B) : DifferentiableOn ℂ (series A) U := by
  intro z hz
  let V := U ∩ {s : ℂ | ‖s‖ < ‖z‖+1}
  have ho : IsOpen V := openU.inter (isOpen_lt continuous_norm continuous_const)
  have hv : z ∈ V := ⟨hz,by simp⟩
  have hB := (norm_nonneg _).trans (hA 0)
  have hd : DifferentiableOn ℂ (series A) V := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (F:=term A) (p_sum.mul_left (B*(‖z‖+1))) _ ho
    · intro n s hs
      exact (bound hA hs.1 n).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_of_lt hs.2) hB) (p_nonneg n))
    · intro n
      have h1 : (↑(n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
      have h2 : (↑(n+2:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
      unfold term diff
      fun_prop (disch:= first | exact h1 | exact h2 | positivity)
  exact (hd.differentiableAt (ho.mem_nhds hv)).differentiableWithinAt

end
#print axioms p_sum
#print axioms p_nonneg
#print axioms openU
#print axioms estimate
#print axioms bound
#print axioms summable
#print axioms size
#print axioms analytic
end GoldbachZfcReduction.ZeroAbel
