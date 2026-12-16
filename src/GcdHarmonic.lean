import ReverseVolume

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdHarmonic
noncomputable section
open Finset Real Filter LogMoment
open AnchorHarmonic (harm approx)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def conv (f : ℕ → ℝ) (X T : ℕ) := ∑ d ∈ Icc 1 T, f d * harm (X/d)
variable {f : ℕ → ℝ}

def rem (f : ℕ → ℝ) (X t : ℕ) := conv f X t - partialSum f t * harm (X/t)


theorem drift_bound {T Y X : ℕ} {ε : ℝ} (ht : 1 ≤ T) (hu : T ≤ Y)
    (he : ∀ t ∈ Icc T Y, |partialSum f t| ≤ ε) :
    |rem f X Y - rem f X T| ≤ ε*(harm (X/T)-harm (X/Y)) := by
  induction Y,hu using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    have h1 := he y (mem_Icc.mpr ⟨hy,Nat.le_succ _⟩)
    have h2 := ih (fun t h => he t (Icc_subset_Icc le_rfl (Nat.le_succ _) h))
    have hv : harm (X/(y+1)) ≤ harm (X/y) :=
      sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc_right (Nat.div_le_div_left (Nat.le_succ _) (ht.trans hy)))
        fun _ _ _ => by positivity
    have hi : rem f X (y+1) - rem f X y =
        partialSum f y * (harm (X/y)-harm (X/(y+1))) := by
      unfold rem conv partialSum
      rw [sum_Icc_succ_top (Nat.succ_pos y),sum_Icc_succ_top (Nat.succ_pos y)]
      ring
    apply (abs_sub_le _ (rem f X y) _).trans
    rw [hi,abs_mul,abs_of_nonneg (sub_nonneg.mpr hv)]
    linarith only [h2,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hv)]

theorem long {T X : ℕ} {ε : ℝ} (ht : 1 ≤ T) (hu : T ≤ X)
    (he : ∀ t ∈ Icc T X, |partialSum f t| ≤ ε) :
    |conv f X X - conv f X T| ≤ 2*ε*(1+Real.log X) := by
  have hv := drift_bound (X:=X) ht hu he
  have hp := (abs_nonneg _).trans (he T (mem_Icc.mpr ⟨le_rfl,hu⟩))
  have hq : harm (X/T) ≤ 1+Real.log X := KernelMass.harmonic_le (Nat.div_le_self X T)
  have hh : ∀ t ∈ Icc T X, |partialSum f t * harm (X/t)| ≤ ε*harm (X/t) := by
    intro t h
    rw [abs_mul,abs_of_nonneg (AnchorFinite.nonneg _)]
    exact mul_le_mul_of_nonneg_right (he t h) (AnchorFinite.nonneg _)
  obtain ⟨l1,u1⟩ := abs_le.mp (hh T (mem_Icc.mpr ⟨le_rfl,hu⟩))
  obtain ⟨l2,u2⟩ := abs_le.mp (hh X (mem_Icc.mpr ⟨hu,le_rfl⟩))
  obtain ⟨l3,u3⟩ := abs_le.mp hv
  unfold rem at l3 u3
  have h4 := mul_le_mul_of_nonneg_left hq hp
  apply abs_le.mpr
  constructor <;> linarith only [l1,l2,l3,u1,u2,u3,h4]

theorem short {X T : ℕ} (hf : ∀ d, 0 < d → |f d| ≤ 1) (hu : T ≤ X) :
    |conv f X T - (partialSum f T * (Real.log X + Real.eulerMascheroniConstant)
      - moment f T)| ≤ 2*(T:ℝ)^2/X := by
  unfold conv partialSum moment
  rw [sum_mul,← sum_sub_distrib,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ Icc 1 T, 2*(T:ℝ)/X := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp hd
      rw [← mul_sub,← mul_sub,abs_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (hf d h1) (abs_nonneg _))
      rw [one_mul]
      exact (approx h1 (h2.trans hu)).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast h2 : (d:ℝ) ≤ T) (by norm_num)) (Nat.cast_nonneg _))
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc]; simp; ring


theorem compare {X T D : ℕ} {ε : ℝ} (hl : 1 ≤ Real.log X) (ht : 1 ≤ T) (hd : T ≤ D)
    (hu : D ≤ X) (hf : ∀ d, 0 < d → |f d| ≤ 1)
    (he : ∀ t ∈ Icc T X, |partialSum f t| ≤ ε) :
    |-moment f D - conv f X X| ≤ 8*ε*Real.log X + 2*(T:ℝ)^2/X := by
  have hg : |Real.log X + Real.eulerMascheroniConstant| ≤ 2*Real.log X := by
    apply abs_le.mpr
    constructor <;> linarith [Real.one_half_lt_eulerMascheroniConstant,
      Real.eulerMascheroniConstant_lt_two_thirds]
  have he' := he T (mem_Icc.mpr ⟨le_rfl,hd.trans hu⟩)
  have hp := (abs_nonneg _).trans he'
  have hk := mul_le_mul he' hg (abs_nonneg _) hp
  rw [← abs_mul] at hk
  obtain ⟨l1,u1⟩ := abs_le.mp hk
  obtain ⟨l2,u2⟩ := abs_le.mp (long ht (hd.trans hu) he)
  obtain ⟨l3,u3⟩ := abs_le.mp (short hf (hd.trans hu))
  obtain ⟨l4,u4⟩ := abs_le.mp (variation ht hd (fun t h => he t (Icc_subset_Icc le_rfl hu h)))
  have h5 := mul_le_mul_of_nonneg_left hl hp
  have hm := Real.log_le_log (by exact_mod_cast ht.trans hd : (0:ℝ)<D) (by exact_mod_cast hu : (D:ℝ) ≤ X)
  apply abs_le.mpr
  constructor <;> linarith only [l1,l2,l3,l4,u1,u2,u3,u4,h5,mul_le_mul_of_nonneg_left hm hp]

end

#print axioms drift_bound
#print axioms long
#print axioms short
#print axioms compare
end GoldbachZfcReduction.GcdHarmonic
