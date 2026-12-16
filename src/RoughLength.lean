import PowerPrefix

set_option autoImplicit false
namespace GoldbachZfcReduction.RoughLength
noncomputable section
open Filter Finset Real PowerLengths Paper7PrimeRows PowerWindow PowerReciprocal
open Paper7PowerCut CollarPower

def length (X Y : ℕ) := ∑ p ∈ active X Y, ((stop X p:ℝ)-Y)

variable {X Y p : ℕ}

theorem lower (hp : p ∈ active X Y) : 1 ≤ mult p := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (bounds hp).2.1.two_le
  rw [mult,le_div_iff₀ (by linarith)]
  linarith

theorem total (hb : sumInv X Y ≤ 56) :
    ∑ p ∈ active X Y, (stop X p:ℝ) ≤ X*56 := by
  apply le_trans _ ((scale_sum X Y).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
  exact sum_le_sum fun _ hp => le_mul_of_one_le_left (Nat.cast_nonneg _) (lower hp)

theorem difference (hg : Good X Y) (hb : sumInv X Y ≤ 56) :
    0 ≤ lengthSum X Y - length X Y ∧ lengthSum X Y - length X Y ≤ 56*X/log X := by
  have hl : 0 < log X := by linarith [hg.big]
  rw [lengthSum,length,← sum_sub_distrib]
  constructor
  · refine sum_nonneg fun p hp => sub_nonneg.mpr (le_mul_of_one_le_left ?_ (lower hp))
    exact sub_nonneg.mpr (by exact_mod_cast (bounds hp).2.2.1.le)
  · have ht := div_le_div_of_nonneg_right (total hb) hl.le
    apply le_trans _ (ht.trans (le_of_eq (by ring)))
    rw [sum_div]
    refine sum_le_sum fun p hp => ?_
    have hp' : (Y:ℝ)+1 ≤ p := by exact_mod_cast (bounds hp).1
    have hd : log X ≤ (p:ℝ)-1 := by linarith [hg.above]
    have hd' := hl.trans_le hd
    rw [show mult p * ((stop X p:ℝ)-Y) - ((stop X p:ℝ)-Y) =
      ((stop X p:ℝ)-Y) / ((p:ℝ)-1) by unfold mult;field_simp;ring]
    exact (div_le_div_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) hd'.le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl hd)

theorem approximation :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |length X (cut X ε) - coeff ε*X| ≤ 232*X/log X := by
  filter_upwards [window,PowerReciprocal.asymptotic,PowerReciprocal.bounded] with X hw ha hb
  intro ε h0 h1
  have hg := (hw ε h0 h1).1
  obtain ⟨h2,h3⟩ := difference hg (hb ε h0 h1)
  obtain ⟨h4,h5⟩ := PowerLengths.gap hg
  have ht := mul_le_mul_of_nonneg_left (ha ε h0 h1) (Nat.cast_nonneg (α:=ℝ) X)
  conv_lhs at ht => lhs; rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X)]
  rw [← abs_mul] at ht
  obtain ⟨h6,h7⟩ := abs_le.mp ht
  have hl : 0 < log X := by linarith [hg.big]
  simp only [abs_le,div_eq_mul_inv] at h3 h5 h6 h7 ⊢
  constructor <;> linarith only [h2,h3,h4,h5,h6,h7,show 0 ≤ (X:ℝ)*(log X)⁻¹ by positivity]

end

#print axioms lower
#print axioms total
#print axioms difference
#print axioms approximation
end GoldbachZfcReduction.RoughLength
