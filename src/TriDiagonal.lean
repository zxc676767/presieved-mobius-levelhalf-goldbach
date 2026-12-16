import TriFull

set_option autoImplicit false
namespace GoldbachZfcReduction.TriDiagonal
noncomputable section
open Finset Real Filter TriFull PairEnergy SplitScale SplitGap RoughLevels LineFlip LineMoment LineSequence WeightedPan ReverseRange
open scoped Classical

theorem size_bound (X Y Z D : ℕ) : (rows X Y Z D).card ≤ Z * dual X D := by
  have hh : rows X Y Z D ⊆ Icc 1 Z ×ˢ Icc 1 (dual X D) := by
    intro r hr
    obtain ⟨hp,hb,_⟩ := data hr
    obtain ⟨h1,_,hz,_⟩ := prime hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h1.pos,hz⟩,hb⟩
  simpa only [card_product,Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hh

theorem bound {X Y Z D : ℕ} (hw : ∀ r ∈ rows X Y Z D, r.1*r.2 ≤ X)
    (R : ℕ) (z : Law) (hz : ∀ r i, |z r i| ≤ 1) :
    diagonal X Y Z R D z ≤ 2*X*((Z:ℝ)*dual X D) := by
  apply le_trans (b:=∑ _r ∈ rows X Y Z D, 2*(X:ℝ))
  · refine sum_le_sum fun r hr => ?_
    have h0 := span hr R
    have hh := hw r hr
    apply le_trans (b:=wt r * ∑ _i ∈ range (size X Y Z R D r), (1:ℝ))
    · refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (wt_pos hr).le
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hz r i) 2
    rw [sum_const,card_range,nsmul_eq_mul,mul_one,wt]
    exact_mod_cast (show r.1*r.2*size X Y Z R D r ≤ 2*X by omega)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast size_bound X Y Z D) (by positivity)

theorem saving (A : ℝ) : ∀ᶠ X : ℕ in atTop, ∀ Y R : ℕ,
    ∀ z : Law, (∀ r i, |z r i| ≤ 1) →
      diagonal X Y (pivot X) R (limit X 1) z ≤ 2*(X:ℝ)^2/(log X)^A := by
  filter_upwards [LineBudget.window,SplitGap.grows (A+10)] with X hw hg
  intro Y R z hz
  have hp : 0 < log X := by linarith [hw.1]
  rw [rpow_add hp,show (log X)^(10:ℝ) = (log X)^10 by norm_cast] at hg
  have hk : (1:ℝ) ≤ K X := by exact_mod_cast hw.2.1
  have he : (log X)^A*(log X)^10 ≤ (K X:ℝ)^2 := hg.trans (le_self_pow₀ hk (by decide))
  apply (bound (fun r hr => (Nat.le_mul_of_pos_right _ hw.2.1).trans
    (hw.2.2.2.2 Y r hr)) R z hz).trans
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (log X)^10 by positivity)
  have ht := (mul_le_mul_of_nonneg_left he
    (show 0 ≤ (pivot X:ℝ)*dual X (limit X 1) by positivity)).trans hw.2.2.2.1
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) X)]

end

#print axioms size_bound
#print axioms bound
#print axioms saving
end GoldbachZfcReduction.TriDiagonal
