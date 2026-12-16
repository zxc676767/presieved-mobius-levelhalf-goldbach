import AnchorHarmonic

/- A finite estimate for the main term. No Euler product input. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.AnchorFinite
noncomputable section
open Finset AnchorHarmonic LogMoment SquareMain EndpointMeans

def rem (X t : ℕ) := conv X t - partialSum (coeff X 1) t * harm (X/t)

theorem nonneg (n : ℕ) : 0 ≤ harm n := sum_nonneg fun _ _ => by positivity

theorem drift_bound {T Y X : ℕ} {ε : ℝ} (ht : 1 ≤ T) (hu : T ≤ Y)
    (he : ∀ t ∈ Icc T Y, |partialSum (coeff X 1) t| ≤ ε) :
    |rem X Y - rem X T| ≤ ε*(harm (X/T)-harm (X/Y)) := by
  induction Y,hu using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    have h1 := he y (mem_Icc.mpr ⟨hy,Nat.le_succ _⟩)
    have h2 := ih (fun t h => he t (Icc_subset_Icc le_rfl (Nat.le_succ _) h))
    have hv : harm (X/(y+1)) ≤ harm (X/y) :=
      sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc_right (Nat.div_le_div_left (Nat.le_succ _) (ht.trans hy)))
        fun _ _ _ => by positivity
    have hi : rem X (y+1) - rem X y =
        partialSum (coeff X 1) y * (harm (X/y)-harm (X/(y+1))) := by
      unfold rem conv partialSum
      rw [sum_Icc_succ_top (Nat.succ_pos y),sum_Icc_succ_top (Nat.succ_pos y)]
      ring
    apply (abs_sub_le _ (rem X y) _).trans
    rw [hi,abs_mul,abs_of_nonneg (sub_nonneg.mpr hv)]
    linarith only [h2,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hv)]

theorem long {T X : ℕ} {ε : ℝ} (ht : 1 ≤ T) (hu : T ≤ X)
    (he : ∀ t ∈ Icc T X, |partialSum (coeff X 1) t| ≤ ε) :
    |kernelSum X X - conv X T| ≤ 2*ε*(1+Real.log X) := by
  have hv := drift_bound ht hu he
  have hp := (abs_nonneg _).trans (he T (mem_Icc.mpr ⟨le_rfl,hu⟩))
  have hq : harm (X/T) ≤ 1+Real.log X := KernelMass.harmonic_le (Nat.div_le_self X T)
  have hh : ∀ t ∈ Icc T X, |partialSum (coeff X 1) t * harm (X/t)| ≤ ε*harm (X/t) := by
    intro t h
    rw [abs_mul,abs_of_nonneg (nonneg _)]
    exact mul_le_mul_of_nonneg_right (he t h) (nonneg _)
  rw [exact_sum]
  obtain ⟨l1,u1⟩ := abs_le.mp (hh T (mem_Icc.mpr ⟨le_rfl,hu⟩))
  obtain ⟨l2,u2⟩ := abs_le.mp (hh X (mem_Icc.mpr ⟨hu,le_rfl⟩))
  obtain ⟨l3,u3⟩ := abs_le.mp hv
  unfold rem at l3 u3
  have h4 := mul_le_mul_of_nonneg_left hq hp
  apply abs_le.mpr
  constructor <;> linarith only [l1,l2,l3,u1,u2,u3,h4]

theorem short {X T : ℕ} (hu : T ≤ X) :
    |conv X T - (partialSum (coeff X 1) T * (Real.log X + Real.eulerMascheroniConstant)
      - moment (coeff X 1) T)| ≤ 2*(T:ℝ)^2/X := by
  unfold conv partialSum moment
  rw [sum_mul,← sum_sub_distrib,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ Icc 1 T, 2*(T:ℝ)/X := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp hd
      rw [← mul_sub,← mul_sub,abs_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (WeightedMoment.unit_coeff X d h1) (abs_nonneg _))
      rw [one_mul]
      exact (approx h1 (h2.trans hu)).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast h2 : (d:ℝ) ≤ T) (by norm_num)) (Nat.cast_nonneg _))
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc]; simp; ring

theorem compare {X T : ℕ} {ε : ℝ} (hl : 1 ≤ Real.log X) (ht : 1 ≤ T) (hu : T ≤ X)
    (he : ∀ t ∈ Icc T X, |partialSum (coeff X 1) t| ≤ ε) :
    |anchor X - kernelSum X X| ≤ 8*ε*Real.log X + 2*(T:ℝ)^2/X := by
  have hg : |Real.log X + Real.eulerMascheroniConstant| ≤ 2*Real.log X := by
    apply abs_le.mpr
    constructor <;> linarith [Real.one_half_lt_eulerMascheroniConstant,
      Real.eulerMascheroniConstant_lt_two_thirds]
  have he' := he T (mem_Icc.mpr ⟨le_rfl,hu⟩)
  have hp := (abs_nonneg _).trans he'
  have hk := mul_le_mul he' hg (abs_nonneg _) hp
  rw [← abs_mul] at hk
  obtain ⟨l1,u1⟩ := abs_le.mp hk
  obtain ⟨l2,u2⟩ := abs_le.mp (long ht hu he)
  obtain ⟨l3,u3⟩ := abs_le.mp (short hu)
  obtain ⟨l4,u4⟩ := abs_le.mp (variation ht hu he)
  unfold anchor
  have h5 := mul_le_mul_of_nonneg_left hl hp
  apply abs_le.mpr
  constructor <;> linarith only [l1,l2,l3,l4,u1,u2,u3,u4,h5]

end

#print axioms nonneg
#print axioms drift_bound
#print axioms long
#print axioms short
#print axioms compare
end GoldbachZfcReduction.AnchorFinite
