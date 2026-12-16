import VaughanScale

set_option autoImplicit false
namespace GoldbachZfcReduction.VaughanDivisors
noncomputable section
open Finset DivisorTail VaughanIdentity VaughanSieve ArithmeticFunction
open scoped ArithmeticFunction
def H (X : ℕ) := 1 + Real.log X

theorem hpos (X : ℕ) : 0 ≤ H X := add_nonneg zero_le_one (Real.log_natCast_nonneg _)

theorem hmono {X Y : ℕ} (h : Y ≤ X) : H Y ≤ H X := by
  unfold H
  apply add_le_add le_rfl
  by_cases he : Y = 0
  · simp [he,Real.log_natCast_nonneg]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

theorem submul (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  have hs : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun z => z.1*z.2) := by
    intro n hn
    obtain ⟨hd,h⟩ := Nat.mem_divisors.mp hn
    obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp hd
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,left_ne_zero_of_mul h⟩,
      Nat.mem_divisors.mpr ⟨hv,right_ne_zero_of_mul h⟩⟩,he⟩
  have hh := (card_le_card hs).trans card_image_le
  rw [card_product] at hh
  unfold tau
  exact_mod_cast hh

theorem first (Y : ℕ) : (∑ k ∈ Icc 1 Y, tau k) ≤ Y * H Y := by
  have he := CoprimeKernel.exchange Y (fun _ _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at he
  unfold tau
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (DivisorTail.harmonic Y) (Nat.cast_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun j _ => by rw [← div_eq_mul_inv]; exact Nat.cast_div_le

theorem second (Y : ℕ) : (∑ k ∈ Icc 1 Y, tau k * (k:ℝ)⁻¹) ≤ H Y ^ 2 := by
  have he := CoprimeKernel.exchange Y (fun a b => (a:ℝ)⁻¹ * (b:ℝ)⁻¹)
  calc
    _ = ∑ n ∈ Icc 1 Y, ∑ d ∈ n.divisors, (d:ℝ)⁻¹ * ((n/d:ℕ):ℝ)⁻¹ := by
      refine sum_congr rfl fun n _ => ?_
      have hs : tau n * (n:ℝ)⁻¹ = ∑ _ ∈ n.divisors, (n:ℝ)⁻¹ := by
        rw [sum_const,nsmul_eq_mul,tau]
      rw [hs]
      refine sum_congr rfl fun d hd => ?_
      rw [← mul_inv,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    _ ≤ (∑ d ∈ Icc 1 Y, (d:ℝ)⁻¹) * H Y := by
      rw [he,sum_mul]
      refine sum_le_sum fun d _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((DivisorTail.harmonic _).trans
        (hmono (Nat.div_le_self _ _))) (by positivity)
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right (DivisorTail.harmonic _) (hpos _)

theorem square (Y : ℕ) : (∑ k ∈ Icc 1 Y, tau k ^ 2) ≤ Y * H Y ^ 3 := by
  calc
    _ ≤ ∑ n ∈ Icc 1 Y, ∑ d ∈ n.divisors, tau d * tau (n/d) := by
      apply sum_le_sum
      intro n _
      have he : tau n ^ 2 = ∑ _ ∈ n.divisors, tau n := by
        rw [sum_const,nsmul_eq_mul,pow_two,tau]
      rw [he]
      refine sum_le_sum fun d hd => ?_
      simpa only [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1] using submul d (n/d)
    _ ≤ (∑ d ∈ Icc 1 Y, tau d * (d:ℝ)⁻¹) * (Y * H Y) := by
      rw [CoprimeKernel.exchange Y (fun d k => tau d * tau k),sum_mul]
      refine sum_le_sum fun d _ => ?_
      rw [← mul_sum]
      have h := (first (Y/d)).trans (mul_le_mul Nat.cast_div_le (hmono (Nat.div_le_self Y d))
        (hpos _) (by positivity))
      exact (mul_le_mul_of_nonneg_left h (show 0 ≤ tau d by unfold tau; positivity)).trans
        (by rw [div_eq_mul_inv]; apply le_of_eq; ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (second Y)
      (mul_nonneg (Nat.cast_nonneg _) (hpos _))).trans (by apply le_of_eq; ring)

theorem long_le (U m : ℕ) : |longMu U m| ≤ tau m := by
  rw [longMu,coe_mul_zeta_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans ?_)
  · intro d _
    rw [high_apply]
    split
    · rw [intCoe_apply]; exact_mod_cast abs_moebius_le_one
    · simp
  · simp [tau,nsmul_eq_mul]

theorem left {M : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 M) (U : ℕ) :
    energy s (c (longMu U)) ≤ M * H M ^ 3 := by
  refine le_trans ?_ (square M)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)
  refine sum_le_sum fun m _ => ?_
  rw [c,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (long_le U m) 2

theorem right (N V : ℕ) :
    energy (Icc 1 N) (c (longLambda V)) ≤ N * (Real.log N)^2 := by
  unfold energy
  refine (sum_le_card_nsmul _ _ ((Real.log N)^2) ?_).trans ?_
  · intro n hn
    rw [c,Complex.norm_real,Real.norm_eq_abs,longLambda,high_apply]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    split
    · rw [abs_of_nonneg vonMangoldt_nonneg]
      exact vonMangoldt_le_log.trans (VaughanReduction.log_le hn)
    · rw [abs_zero]; exact Real.log_natCast_nonneg _
  · simp [Nat.card_Icc,nsmul_eq_mul]

end

#print axioms hpos
#print axioms hmono
#print axioms submul
#print axioms first
#print axioms second
#print axioms square
#print axioms long_le
#print axioms left
#print axioms right
end GoldbachZfcReduction.VaughanDivisors
