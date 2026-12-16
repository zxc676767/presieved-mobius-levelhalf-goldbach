import SquareWindow

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Expanded
noncomputable section
open Filter Finset SquareWindow SquareScales SquareTransfer Paper7Square
open UniformTransfer BVMaximum BVPublished BVSmall BVMean

def MaximalInput (u : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop,
    ∀ Q : ℕ, 1 ≤ Q → (Q:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+u) →
      (∑ q ∈ Icc 1 Q, worst X q) ≤ B*scale X b

/-- All sufficiently large X, including odd X. No lower bound on a prime-pair count. -/
def Expanded (u : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ X : ℕ in atTop, ∀ y : ℝ, bottom X A ≤ y → y ≤ top X A u →
      |branch X ⌊y⌋₊| ≤ K*scale X A

theorem transfer {u : ℝ} (hu : 0 ≤ u) (hbv : MaximalInput u)
    (hd : OrdinaryRange.Decay) : Expanded u := by
  intro A ha
  obtain ⟨B,hb,hB⟩ := hbv (2*A+6) (by linarith)
  obtain ⟨C,hc,hC⟩ := Paper7Ordinary.means hd ha
  refine ⟨10+2*B+12*C,by positivity,?_⟩
  filter_upwards [hB,hC,ranges ha] with X hbv' hm hx
  obtain ⟨hl,hmn,hz,_⟩ := hx
  have hL : 0 < Real.log X := by linarith
  intro y hlo hhi
  have hy : 0 ≤ y := le_trans (by unfold bottom root; positivity) hlo
  obtain ⟨h1,h2⟩ := lower_cut hz hlo
  have hq := upper_cut hl hy hhi
  have hp : 1 ≤ (Z X A)^2*⌊y⌋₊ :=
    Nat.mul_pos (pow_pos hz 2) (hz.trans h1)
  have he := hq.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by linarith)))
  rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at he
  have h3 : (Z X A)^2*⌊y⌋₊ ≤ Nat.sqrt X := Nat.le_sqrt'.mpr (by exact_mod_cast he)
  have h4 := ((Nat.le_mul_of_pos_left _ (pow_pos hz 2)).trans h3).trans (Nat.sqrt_le_self X)
  have hf : PrefixInput X ((Z X A)^2*⌊y⌋₊) (2*A+5) B (worst X) := by
    refine ⟨envelope X _,?_⟩
    rw [show 2*A+5+1=2*A+6 by ring]
    apply le_trans _ (hbv' _ hp hq)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
      fun q _ _ => BVMaximum.nonneg X q
  apply estimate hz h1 h4 hl rfl h3 hmn hc _ hf
  intro a ha' j hj
  rw [plain_eq]
  obtain ⟨h5,h6⟩ := mem_Icc.mp hj
  exact hm a (Icc_subset_Icc (by decide : 1 ≤ 2) le_rfl ha') j
    (h2.trans (by exact_mod_cast h5)) (h6.trans h4)

theorem from_characters (sw : SiegelWalfisz) (bm : BasicMean) : Expanded 8 := by
  refine transfer (by norm_num) ?_ (ProgressionDecay.ordinary (BVOutcome.progressions sw bm))
  intro b hb
  obtain ⟨K,hk,h⟩ := maximal sw bm hb
  refine ⟨K,hk,?_⟩
  filter_upwards [h] with X ht
  exact fun Q _ hu => ht Q hu

theorem from_bv (bv : BombieriVinogradov) : Expanded 6 := by
  refine transfer (by norm_num) ?_ (ProgressionDecay.ordinary (BVPublished.progressions bv))
  intro b hb
  obtain ⟨C,hc,ht⟩ := sharp_level bv hb
  exact ⟨65*C,by positivity,ht⟩

theorem original {u : ℝ} (hu : u ≤ 16) (h : Expanded u) : PartTwo := by
  intro A ha
  obtain ⟨K,hk,hK⟩ := h A ha
  refine ⟨K,hk,?_⟩
  filter_upwards [hK,inclusion ha hu] with X hX hi
  exact fun _ y hlo hhi => hX y (hi.1.trans (hi.2.1.trans hlo)) (hhi.trans hi.2.2.2)

end

#print axioms transfer
#print axioms from_characters
#print axioms from_bv
#print axioms original
end GoldbachZfcReduction.Paper7Expanded
