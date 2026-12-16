import BVMaximum

set_option autoImplicit false
namespace GoldbachZfcReduction.BVPublished
noncomputable section
open Filter Finset BVMaximum UniformTransfer SquareScales Paper7Ordinary
open BVMean

/-- The integer specialization of the two-term Bombieri--Vinogradov
    inequality in Vaughan's notes, pp. 3-4. The real-prefix version
    bounds this finite maximum by inclusion. -/
def BombieriVinogradov : Prop :=
  ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ,
    1 ≤ Q → (Q:ℝ) ≤ Real.sqrt X →
    (∑ q ∈ Icc 1 Q, worst X q) ≤
      C*(scale X b + Real.sqrt X*Q*(Real.log ((X:ℝ)*Q))^6)

theorem cutoff {X Q : ℕ} {b : ℝ} (hb : 0 < b) (hl : 1 ≤ Real.log X)
    (hq : (Q:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+6)) :
    (Q:ℝ) ≤ Real.sqrt X ∧ Real.sqrt X*Q*(Real.log X)^6 ≤ scale X b := by
  have hp : 0 < Real.log X := by linarith
  refine ⟨hq.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by linarith))),?_⟩
  have hm := mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg X)
  rw [← mul_div_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hm
  have he := scale_add hp b 6
  rw [show (Real.log X)^(6:ℝ) = (Real.log X)^6 by norm_cast] at he
  rw [mul_comm,← he]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem logarithm {X Q : ℕ} (hx : 1 ≤ X) (hq : 1 ≤ Q) (hu : (Q:ℝ) ≤ Real.sqrt X) :
    Real.sqrt X*Q*(Real.log ((X:ℝ)*Q))^6 ≤ 64*(Real.sqrt X*Q*(Real.log X)^6) := by
  have hX : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have ht := hu.trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩ :
    Real.sqrt X ≤ (X:ℝ))
  have he := Real.log_le_log (by linarith : (0:ℝ) < Q) ht
  have h1 := Real.log_nonneg hX
  have h2 := Real.log_nonneg hQ
  rw [Real.log_mul (by linarith : (X:ℝ) ≠ 0) (by linarith : (Q:ℝ) ≠ 0)]
  calc
    _ ≤ Real.sqrt X*Q*(2*Real.log X)^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
    _ = _ := by ring

theorem sharp_level (bv : BombieriVinogradov) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ,
      1 ≤ Q → (Q:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+6) →
      (∑ q ∈ Icc 1 Q, worst X q) ≤ 65*C*scale X b := by
  obtain ⟨C,hc,ht⟩ := bv b hb
  refine ⟨C,hc,?_⟩
  filter_upwards [ht,absorb b] with X h hx
  intro Q hq hu
  obtain ⟨h1,h2⟩ := cutoff hb hx.2.1 hu
  have he := logarithm (by have := hx.1; omega) hq h1
  apply (h Q hq h1).trans
  have hw := he.trans (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 64))
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) hc).trans
  exact le_of_eq (by ring)

theorem progressions (bv : BombieriVinogradov) : Progressions := by
  intro A ha
  obtain ⟨C,hc,ht⟩ := sharp_level bv (b:=2*A+6) (by linarith)
  refine ⟨65*C,by positivity,?_⟩
  filter_upwards [ht,absorb A,ModThree.level_three A] with X h hx h3
  intro _
  refine ⟨worst X,envelope X _,?_⟩
  rw [show 2*A+5+1=2*A+6 by ring]
  have hl := hx.2.1
  have hp : 0 < Real.log X := by linarith
  have hu : (level X A:ℝ) ≤ Real.sqrt X/(Real.log X)^(2*A+6+6) := by
    rw [level]
    apply (Nat.floor_le (by positivity)).trans
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide : 1 ≤ 2) le_rfl)
    (fun q _ _ => nonneg X q)).trans (h _ (by omega) hu)

end

#print axioms cutoff
#print axioms logarithm
#print axioms sharp_level
#print axioms progressions
end GoldbachZfcReduction.BVPublished
