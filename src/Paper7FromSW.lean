import VaughanMoment
import Paper7Theorem12

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7FromSW
noncomputable section
open Filter Finset BVCharacter BVSmall BVMaximum Paper7Ordinary
open UniformTransfer Paper7Expanded Paper7Theorem12

/-- No basic mean value or averaged progression hypothesis. -/
theorem uniform_bv (sw : SiegelWalfisz) {b : ℝ} (hb : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ,
      (Q:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+8) →
      (∑ q ∈ Icc 1 Q, family X q) ≤ B*scale X b := by
  obtain ⟨K,hk,h⟩ := VaughanMoment.uniform sw (s:=b+3) (by linarith)
  refine ⟨18*K+1,by positivity,?_⟩
  filter_upwards [h,absorb b] with X hm hx
  exact fun _ hq => BVOutcome.total hb hk hx.2.1 hx.2.2 hq hm

theorem progressions (sw : SiegelWalfisz) : Progressions := by
  intro A ha
  obtain ⟨B,hb,h⟩ := uniform_bv sw (b:=2*A+6) (by linarith)
  refine ⟨B,hb,?_⟩
  filter_upwards [h,absorb A] with X ht hx
  intro _
  refine ⟨family X,BVWeights.all_classes,?_⟩
  rw [show 2*A+5+1=2*A+6 by ring]
  apply le_trans _ (ht _ (BVOutcome.level_cut A hx.2.1))
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
    fun q _ _ => family_nonneg X q

theorem maximal (sw : SiegelWalfisz) : MaximalInput 8 := by
  intro b hb
  obtain ⟨B,hb',h⟩ := uniform_bv sw hb
  refine ⟨B,hb',?_⟩
  filter_upwards [h] with X ht
  intro Q _ hq
  exact (sum_le_sum (fun q hq' => characters X (q:=q) (mem_Icc.mp hq').1)).trans (ht Q hq)

theorem expanded (sw : SiegelWalfisz) : Expanded 8 :=
  transfer (by norm_num) (maximal sw) (ProgressionDecay.ordinary (progressions sw))

/-- Original Part (i), original Part (ii) and the enlarged window from one input. -/
theorem theorem12 (sw : SiegelWalfisz) : Statement ∧ Window 22 := by
  convert assemble (u:=8) (by norm_num) (expanded sw) using 1
  norm_num

end

#print axioms uniform_bv
#print axioms progressions
#print axioms maximal
#print axioms expanded
#print axioms theorem12
end GoldbachZfcReduction.Paper7FromSW
