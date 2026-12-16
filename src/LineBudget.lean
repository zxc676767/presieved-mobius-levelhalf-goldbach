import LineFlip

set_option autoImplicit false
namespace GoldbachZfcReduction.LineBudget
noncomputable section
open Finset Real Filter LineFlip ReverseRange DivisorTail Paper7PrimeRows SplitScale SplitGap RoughLevels WeightedPan
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

variable {X Y Z D : ℕ}

theorem reciprocal (hl : 1 ≤ log X) (hb : PowerReciprocal.sumInv X Y ≤ 56) (Z D : ℕ) :
    ∑ r ∈ rows X Y Z D, (↑(r.1*r.2):ℝ)⁻¹ ≤ 112*log X := by
  have hv : dual X D ≤ X := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hi : rows X Y Z D ⊆ active X Y ×ˢ Icc 1 X :=
    fun r hr => mem_product.mpr ⟨LineFlip.subset _ _ _ (mem_product.mp (mem_filter.mp hr).1).1,
      Icc_subset_Icc le_rfl hv (data hr).2.1⟩
  apply (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)).trans
  simp only [sum_product,Nat.cast_mul,mul_inv,← mul_sum,← sum_mul]
  have ht : (∑ p ∈ active X Y, (p:ℝ)⁻¹) ≤ 56 := by
    apply le_trans _ hb
    refine sum_le_sum fun p hp => ?_
    have h1 : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1.one_lt
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by linarith : (0:ℝ) < p-1) (by linarith : (p:ℝ)-1 ≤ p)
  apply (mul_le_mul ht (DivisorTail.harmonic X)
    (sum_nonneg fun _ _ => by positivity) (by norm_num)).trans
  linarith

theorem count_tau (hl : 1 ≤ log X) (Y Z D : ℕ) :
    ∑ r ∈ rows X Y Z D, tau r.2 ≤ (Z:ℝ)*(dual X D)*(2*log X) := by
  have hi : rows X Y Z D ⊆ Icc 1 Z ×ˢ Icc 1 (dual X D) := by
    intro r hr
    obtain ⟨hp,hb,_⟩ := data hr
    obtain ⟨h1,_,hz,_⟩ := prime hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h1.pos,hz⟩,hb⟩
  apply (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by unfold tau;positivity)).trans
  simp only [sum_product,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (VaughanDivisors.first _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hv : dual X D ≤ X := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  apply (VaughanDivisors.hmono hv).trans
  unfold VaughanDivisors.H
  linarith

theorem volume {X : ℕ} (hx : 0 < X) (hl : 0 < log X)
    (hz : (pivot X:ℝ)*(K X:ℝ)^2 ≤ √X) :
    (pivot X:ℝ)*(dual X (limit X 1):ℝ)*(K X:ℝ)^2 ≤ X*(log X)^10 := by
  have hh := ProductFlip.upper (A:=1) hx hl
  rw [show (1:ℝ)+1+8 = (↑(10:ℕ):ℝ) by norm_num,rpow_natCast] at hh
  have he := mul_le_mul hz hh (by positivity) (sqrt_nonneg _)
  rw [← mul_assoc (√(X:ℝ)) (√(X:ℝ)),mul_self_sqrt (Nat.cast_nonneg _)] at he
  exact (le_of_eq (by ring)).trans he

theorem window : ∀ᶠ X : ℕ in atTop, 1 ≤ log X ∧ 1 ≤ K X ∧ K X ≤ X ∧
    (pivot X:ℝ)*(dual X (limit X 1):ℝ)*(K X:ℝ)^2 ≤ X*(log X)^10 ∧
    ∀ Y r, r ∈ rows X Y (pivot X) (limit X 1) → r.1*r.2*K X ≤ X := by
  filter_upwards [SplitScale.basic,SplitGap.bounds,GcdWindow.small,
    ReverseScalar.powers,SplitGap.spacing,eventually_ge_atTop 1] with X hl hk ht hv hs hx
  have hp : 0 < log X := by linarith [hl.1]
  refine ⟨hl.1,hk.1,GcdSavings.size hx ht,volume hx hp hv.1,?_⟩
  intro Y r hr
  obtain ⟨h,hb,_⟩ := data hr
  have hh := hs _ (prime h).2.2.1 _ ((mem_Icc.mp hb).2.trans (le_max_right ..))
  have he : edge X ≤ X := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)/(log X)^9)).trans
    exact div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hl.1)
  rw [mul_assoc 8,mul_assoc 8] at hh
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans (hh.trans he)

end

#print axioms reciprocal
#print axioms count_tau
#print axioms volume
#print axioms window
end GoldbachZfcReduction.LineBudget
