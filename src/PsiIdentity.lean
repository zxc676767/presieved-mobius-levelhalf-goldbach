import Paper7Literal
import Paper7MassRepair
import AnchorHarmonic
import MertensIdentity

set_option autoImplicit false
namespace GoldbachZfcReduction.PsiIdentity
noncomputable section
open Finset Filter Real LogMoment MertensIdentity CoprimeKernel ModThree AnchorHarmonic

def A (X : ℕ) := log X + eulerMascheroniConstant

def cell (X d k : ℕ) :=
  mu d * (A X - log d) - (X:ℝ) * (mu d / d) * (k:ℝ)⁻¹

def row (X d : ℕ) := ∑ k ∈ Icc 1 (X/d), cell X d k

theorem harmonic_unit {X : ℕ} (hx : 1 ≤ X) :
    (∑ d ∈ Icc 1 X, mu d / d * harm (X/d)) = 1 := by
  have hv : ∀ n : ℕ, (∑ d ∈ n.divisors, mu d) = if n=1 then 1 else 0 := by
    intro n
    have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R:=ℝ))
    simpa only [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.one_apply,mu] using h
  simp only [harm,mul_sum]
  rw [← exchange X (fun d k => mu d / d * (k:ℝ)⁻¹)]
  calc
    _ = ∑ n ∈ Icc 1 X, (∑ d ∈ n.divisors, mu d) / n := by
      refine sum_congr rfl fun n _ => ?_
      rw [sum_div]
      refine sum_congr rfl fun d hd => ?_
      have h : (n:ℝ) = d * (↑(n/d:ℕ):ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
      rw [h,← div_eq_mul_inv,div_div]
    _ = _ := by
      simp only [hv,ite_div,zero_div,sum_ite_eq',if_pos (mem_Icc.mpr ⟨le_rfl,hx⟩)]
      norm_num

theorem exact_sum {X : ℕ} (hx : 1 ≤ X) :
    (∑ d ∈ Icc 1 X, row X d) = A X + err X := by
  have h := exchange X (fun d _ => Paper7Cut.weight d)
  simp only [Paper7Cut.kernel,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at h
  have hp : psi X = _ := h
  simp only [row,cell,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,
    Nat.add_sub_cancel,← mul_sum,← mul_assoc]
  have hq : (∑ d ∈ Icc 1 X, (X:ℝ)*(mu d/d)*harm (X/d)) = X := by
    simp_rw [mul_assoc,← mul_sum,harmonic_unit hx,mul_one]
  unfold harm at hq
  rw [hq,err,hp]
  have ha := congrArg (fun t : ℝ => t*A X) (floor_sum hx)
  dsimp only at ha
  rw [sum_mul,one_mul] at ha
  conv_rhs => rw [← ha,← add_sub_assoc,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  unfold Paper7Cut.weight mu
  ring

theorem A_bound {X : ℕ} (hl : 1 ≤ log X) : |A X| ≤ 2 * log X := by
  unfold A
  exact abs_le.mpr ⟨by linarith [one_half_lt_eulerMascheroniConstant],
    by linarith [eulerMascheroniConstant_lt_two_thirds]⟩

theorem short {X d : ℕ} (hl : 1 ≤ log X) (hd : 1 ≤ d) (hu : d ≤ X) :
    |row X d| ≤ 5 * log X := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hx : (0:ℝ) < X := by exact_mod_cast hd.trans hu
  have h1 : (X:ℝ)/d ≤ (↑(X/d:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ hp]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (X/d))).le
  have h2 : |(↑(X/d:ℕ):ℝ) - (X:ℝ)/d| ≤ 1 := by
    have h0 : (↑(X/d:ℕ):ℝ) ≤ (X:ℝ)/d := Nat.cast_div_le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h3 : |A X - log d| ≤ 3 * log X := by
    have hb := abs_le.mp (A_bound hl)
    have hl1 := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
    have hl2 := log_le_log hp (show (d:ℝ) ≤ X by exact_mod_cast hu)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h4 := mul_le_mul_of_nonneg_left (approx hd hu) (div_pos hx hp).le
  rw [show (X:ℝ)/d*(2*d/X) = 2 by field_simp; ring] at h4
  have h5 := mul_le_mul h2 h3 (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at h5
  rw [← abs_of_pos (div_pos hx hp),← abs_mul] at h4
  have he : row X d = mu d * (((↑(X/d:ℕ):ℝ) - (X:ℝ)/d) * (A X - log d) -
      (X:ℝ)/d*(harm (X/d) - (A X - log d))) := by
    simp only [row,cell,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,
      Nat.add_sub_cancel,← mul_sum,harm]
    ring
  rw [he,abs_mul]
  refine (mul_le_mul (MertensIdentity.unit d) (abs_sub _ _) (abs_nonneg _) zero_le_one).trans ?_
  unfold A at *
  linarith only [hl,h4,h5]

end

#print axioms harmonic_unit
#print axioms exact_sum
#print axioms A_bound
#print axioms short
end GoldbachZfcReduction.PsiIdentity
