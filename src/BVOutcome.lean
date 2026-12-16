import BVLarge

set_option autoImplicit false
namespace GoldbachZfcReduction.BVOutcome
noncomputable section
open Filter Finset BVCharacter BVConductor SquareScales UniformTransfer
open BVSmall BVMean Paper7Ordinary

theorem level_cut (A : ℝ) {X : ℕ} (hl : 1 ≤ Real.log X) :
    (level X A:ℝ) ≤ Real.sqrt X/(Real.log X)^((2*A+6)+8) := by
  have hp : 0 < Real.log X := by linarith
  rw [level]
  apply (Nat.floor_le (by positivity)).trans
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hl (by linarith))

theorem total {X Q : ℕ} {b K : ℝ} (hb : 0 < b) (hk : 0 ≤ K)
    (hl : 1 ≤ Real.log X) (hx : minorCost X ≤ scale X b)
    (hq : (Q:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+8))
    (hm : ∀ N : ℕ, 1 ≤ N → (N:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+3+5) →
      BVAbel.moment (weight X) N ≤ K*scale X (b+3)*N) :
    (∑ q ∈ Icc 1 Q, family X q) ≤ (18*K+1)*scale X b := by
  have hp : 0 < Real.log X := by linarith
  have hu : Q ≤ Nat.sqrt X := by
    have he := hq.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by linarith)))
    rw [Nat.le_sqrt]
    have h := mul_le_mul he he (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
    exact_mod_cast h
  have hqX := hu.trans (Nat.sqrt_le_self _)
  have hM := BVAbel.partial_sum
    (show 0 ≤ K*scale X (b+3) by unfold scale; positivity) hqX hl (f:=weight X)
    (fun j hj => hm j (mem_Icc.mp hj).1 (by
      rw [show b+3+5=b+8 by ring]
      exact (Nat.cast_le.mpr (mem_Icc.mp hj).2).trans hq))
  have hc : (Q:ℝ)*(3*(Real.log X)^2) ≤ scale X b := by
    apply le_trans _ hx
    unfold minorCost
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [show (Q:ℝ) ≤ Nat.sqrt X by exact_mod_cast hu])
      (by positivity)
  have hr := scale_add hp b 3
  rw [show (Real.log X)^(3:ℝ) = (Real.log X)^3 by norm_cast] at hr
  apply (BVWeights.all_moduli hl hqX).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hM (by positivity)) hc).trans
  rw [show 6*(Real.log X)^2 * (3*(K*scale X (b+3))*Real.log X) =
    18*K*((Real.log X)^3*scale X (b+3)) by ring,hr]
  exact le_of_eq (by ring)

/-- Maximal estimate simultaneously for all reduced classes, also for odd X. -/
theorem uniform_bv (sw : SiegelWalfisz) (bm : BasicMean) {b : ℝ} (hb : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ,
      (Q:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+8) →
      (∑ q ∈ Icc 1 Q, family X q) ≤ B*scale X b := by
  obtain ⟨K,hk,h⟩ := BVLarge.uniform sw bm (s:=b+3) (by linarith)
  refine ⟨18*K+1,by positivity,?_⟩
  filter_upwards [h,absorb b] with X hm hx
  exact fun _ hq => total hb hk hx.2.1 hx.2.2 hq hm

theorem progressions (sw : SiegelWalfisz) (bm : BasicMean) : Progressions := by
  intro A ha
  obtain ⟨B,hb,h⟩ := uniform_bv sw bm (b:=2*A+6) (by linarith)
  refine ⟨B,hb,?_⟩
  filter_upwards [h,absorb A] with X ht hx
  intro _
  refine ⟨family X,BVWeights.all_classes,?_⟩
  rw [show 2*A+5+1=2*A+6 by ring]
  apply le_trans _ (ht _ (level_cut A hx.2.1))
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
    fun q _ _ => family_nonneg X q

end

#print axioms level_cut
#print axioms total
#print axioms uniform_bv
#print axioms progressions
end GoldbachZfcReduction.BVOutcome
