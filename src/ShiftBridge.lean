import ShiftBad
import ShiftWave
import DualTail

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftBridge
noncomputable section
open Filter Finset Real DualPairs DualCounting DualBand ShiftBad SquareScales ShiftWave
open UniformTransfer QuarterRange CollarPower RoughTail
open scoped Classical

def bare (T : ℕ) (ε : ℝ) (X : ℕ) := moving T (start T) (fun n => cut n ε) X

theorem remove {T X : ℕ} (he : Even X) (ε : ℝ) :
    |bare T ε X - ∑ z ∈ domain T, kernel T ε z X| ≤
      ∑ z ∈ bad T X, |atom (start T) z X| := by
  rw [bare,moving,RankMax.tail,← sum_sub_distrib,bad,sum_filter]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun z h => ?_
  rw [DualGrid.pair z h X ε,if_pos he]
  obtain ⟨_,hp,hm,_⟩ := mem_filter.mp h
  by_cases hu : z.1*z.2+2 ≤ X
  · by_cases h1 : cut X ε < z.1 ∧ cut X ε < z.2
    · by_cases h2 : z.1 ∣ X ∨ z.2 ∣ X
      · have hh : z ∉ rows X (cut X ε) := by rw [mem_rows]; tauto
        rw [if_neg hh,if_pos h2,if_pos (lt_min h1.1 h1.2),sub_zero]
      · have hh : z ∈ rows X (cut X ε) := (mem_rows _).mpr
          ⟨h1.1,h1.2,hu,hp,hm,not_or.mp h2⟩
        simp [hh,h2,h1.1,h1.2,atom,ShiftFibres.index,mul_comm]
    · have hh : z ∉ rows X (cut X ε) := by rw [mem_rows]; tauto
      rw [if_neg hh,if_neg (mt lt_min_iff.mp h1),sub_zero,abs_zero]
      split <;> simp
  have hh : z ∉ rows X (cut X ε) := by rw [mem_rows]; tauto
  have hs : X-z.1*z.2 ≤ start T := by unfold start; omega
  simp [hh,atom,ShiftFibres.index,RoughTail.zero hs]

theorem sparse {A : ℝ} (_ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℕ in atTop, ∀ X ∈ block T, ∀ ε : ℝ,
      |bare T ε X - ∑ z ∈ domain T, kernel T ε z X| ≤ K * scale T A := by
  obtain ⟨B,hb,hB⟩ := Paper4Divisors.divisor_growth
  refine ⟨8*B,by positivity,?_⟩
  filter_upwards [absorb A,margin (A+2) (1/8) (by norm_num)] with T ht hm
  intro X hx ε
  obtain ⟨_,hu,he⟩ := inside hx
  have hp : 0 < X := (mem_Icc.mp (subset _ _ hx)).1
  have hT : 0 < (T:ℝ) := by exact_mod_cast hp.trans_le hu
  have hl : 0 < log T := by linarith [ht.2.1]
  have hr : 0 ≤ root T (1/8) := by unfold root; positivity
  apply (remove he ε).trans
  apply le_trans (b:=∑ _z ∈ bad T X, log T*(B*root T (1/8)*log T))
  · refine sum_le_sum fun z hz => ?_
    have hs := (mem_filter.mp hz).1
    rw [atom,abs_mul,abs_of_nonneg (log_natCast_nonneg _)]
    exact mul_le_mul (log_le_log (by exact_mod_cast (mem_filter.mp hs).2.2.1.pos)
      (by exact_mod_cast second z hs)) (DualExceptions.point hb.le hB hu _ _) (abs_nonneg _) hl.le
  rw [sum_const,nsmul_eq_mul,scale,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hv : root T (1/8)*(log T)^A*(log T)^2 ≤ root T (1/4) := by
    rw [mul_assoc,show (log T)^A*(log T)^2 = (log T)^(A+2) by rw [rpow_add hl]; norm_cast]
    apply (mul_le_mul_of_nonneg_left (hm.trans (half_le_self hr)) hr).trans
    rw [root,← rpow_add hT,show (1:ℝ)/8+1/8=1/4 by norm_num]
    rfl
  have ht' := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (bad T X).card)
  linarith only [mul_le_mul_of_nonneg_right (ht'.trans (number hp hu hl)) hb.le]

theorem pointwise {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ X ∈ block T,
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
        |DualMean.residual X ε - bare T ε X| ≤ C*scale T A := by
  obtain ⟨B,hb,hB⟩ := sparse ha
  obtain ⟨C,hc,hC⟩ := DualMean.move ha
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [hB,hC] with T h h'
  intro X hx ε h0 h1
  obtain ⟨ht,hu,he⟩ := inside hx
  have hh := h' X hu ht ε h0 h1
  rw [DualMean.evenPart,if_pos he] at hh
  have hv := h X hx ε
  rw [abs_sub_comm] at hv
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add hh hv)

theorem original {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ X ∈ block T,
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → ∀ D : ℕ → ℕ, RoughTotal.admissible X (cut X ε) A D →
        |DualMean.residual X ε - RoughPrimeSum.pure X (cut X ε) D| ≤ C*scale T A := by
  obtain ⟨C,hc,hC⟩ := Paper7Hyperbola.expansion ha
  refine ⟨C*2^A,by positivity,?_⟩
  filter_upwards [DualMean.eventual hC,DualMean.eventual PowerWindow.window] with T h hw
  intro X hX ε h0 h1 D hd
  obtain ⟨ht,hx,he⟩ := inside hX
  have hs := DualLevel.logs (hw X ht ε h0 h1).1 ht hx
  have hl : 0 < log X := by linarith [hs.1]
  have hl' : 0 < log T := hl.trans_le hs.2.1
  apply (h X ht he ε h0 h1 D hd).trans
  have hv := rpow_le_rpow hl'.le (by linarith [hs.1,hs.2.2] : log T ≤ 2*log X) ha.le
  rw [mul_rpow (by norm_num) hl.le] at hv
  rw [scale,scale,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hu := mul_le_mul (Nat.cast_le.mpr hx) hv (by positivity) (by positivity : 0 ≤ (T:ℝ))
  linarith only [mul_le_mul_of_nonneg_left hu hc.le]

end

#print axioms remove
#print axioms sparse
#print axioms pointwise
#print axioms original
end GoldbachZfcReduction.ShiftBridge
