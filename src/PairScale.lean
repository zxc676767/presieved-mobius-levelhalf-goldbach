import PairEnergy

set_option autoImplicit false
namespace GoldbachZfcReduction.PairScale
noncomputable section
open Finset Real Filter PairEnergy LagTail LineSequence LineFlip SplitScale SplitGap RoughLevels
open scoped Classical

theorem rangeG : ∀ᶠ X : ℕ in atTop, 1 ≤ limitG X ∧ limitG X ≤ K X := by
  filter_upwards [SplitGap.grows 81,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)] with X h hl
  have ht : 2 ≤ log X := hl
  have hp : 0 < VaughanDivisors.H X := by unfold VaughanDivisors.H; linarith
  rw [show (log X)^(81:ℝ) = (log X)^81 by norm_cast] at h
  exact ⟨Nat.ceil_pos.mpr (pow_pos hp 40),Nat.cast_le.mp ((LagSpacing.budget ht).trans h)⟩

theorem upper : ∀ᶠ X : ℕ in atTop, ∀ Y R : ℕ, ∀ z : Law, (∀ r i, |z r i| ≤ 1) →
    let E := PairEnergy.norm X Y (pivot X) R (limit X 1) z
    let F := PairEnergy.cross X Y (pivot X) R (limit X 1) (limitG X) z
    E - 2*F ≤ 26*(X:ℝ)^2 / (log X)^8 := by
  filter_upwards [rangeG,LineBudget.window] with X hg hw
  intro Y R z hz
  dsimp only
  have hl : 0 < log X := by linarith [hw.1]
  have hp : (0:ℝ) < limitG X := by exact_mod_cast (show 0 < limitG X from hg.1)
  have ht := PairEnergy.total hg.1 (Y:=Y) (Z:=pivot X) (D:=limit X 1)
    (fun r hr => (Nat.mul_le_mul_left _ hg.2).trans (hw.2.2.2.2 _ _ hr)) R z hz
  apply le_of_mul_le_mul_left _ hp
  apply ht.trans
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right (LagTail.scale hw.1)
    (show 0 ≤ 26*(X:ℝ)^2 by positivity) using 1
  ring

theorem small {c : ℝ} (hc : 0 < c) : ∀ᶠ X : ℕ in atTop, ∀ Y R : ℕ,
    ∀ z : Law, (∀ r i, |z r i| ≤ 1) →
    (log X)^5 * PairEnergy.cross X Y (pivot X) R (limit X 1) (limitG X) z ≤ c*(X:ℝ)^2 →
    (log X)^5 * PairEnergy.norm X Y (pivot X) R (limit X 1) z ≤ 3*c*(X:ℝ)^2 := by
  filter_upwards [upper,SplitScale.basic,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (26/c))] with X h hl ht
  intro Y R z hz he
  have hp : 0 < log X := by linarith [hl.1]
  have h0 : 26/c ≤ log X := ht
  have hu : 26 ≤ c*(log X)^3 := by
    have hh : log X ≤ (log X)^3 := le_self_pow₀ hl.1 (by decide)
    linarith only [(div_le_iff₀ hc).mp h0,mul_le_mul_of_nonneg_left hh hc.le]
  have hd := h Y R z hz
  dsimp only at hd
  have hn : (log X)^5 * (26*(X:ℝ)^2 / (log X)^8) ≤ c*(X:ℝ)^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (X:ℝ)^2 * (log X)^5 by positivity)]
  linarith only [hn,he,mul_le_mul_of_nonneg_left hd (show 0 ≤ (log X)^5 by positivity)]

end

#print axioms rangeG
#print axioms upper
#print axioms small
end GoldbachZfcReduction.PairScale
