import GcdUniform
import GcdTail
import GcdHarmonic

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdBias
noncomputable section
open Finset Real Filter DivisorTail SquareScales GcdSavings QuarterRange ReverseModel
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

variable {A : ℝ}

theorem tail (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ a : ℕ, 0 < a → (a:ℝ) ≤ root X (1/768) →
      |a * LevelHalf.localFactor X a - GcdConv.total X a X| ≤ C*tau a/(log X)^A := by
  obtain ⟨C,hc,hC⟩ := GcdSavings.bound A
  refine ⟨C*KernelQuarter.total^2,by positivity,?_⟩
  filter_upwards [hC,eventually_ge_atTop 2] with X hb hx
  have hp : (1:ℝ) < X := by exact_mod_cast (show 1 < X from hx)
  have hl := log_pos hp
  have h0 : (0:ℝ) < X := by linarith
  have hr : √(root X (1/48)) ≤ root X (1/4) := by
    unfold root
    rw [sqrt_eq_rpow,← rpow_mul h0.le]
    exact rpow_le_rpow_of_exponent_le hp.le (by norm_num)
  intro a ha hu
  apply le_trans (GcdTail.tail ha (by omega : 0 < X))
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by unfold root;positivity) hr)
  apply le_trans _ (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (tau_one ha))
    (by positivity))
  convert mul_le_mul_of_nonneg_right (hb a ha hu) (sq_nonneg KernelQuarter.total) using 1 <;> ring

theorem start_bound (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, 2*(start X:ℝ)^2/X ≤ 8/(log X)^A := by
  filter_upwards [QuarterRange.range ha] with X h
  obtain ⟨hx,hl,_,hr,hu,hb⟩ := h
  have hp : 0 < log X := by linarith
  have h0 : 0 < X := by omega
  obtain ⟨_,hd,ht⟩ := hb (cap X A) (hr.trans hu) le_rfl
  have hs := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hl (by linarith : A ≤ A+1)) (sq_nonneg (start X:ℝ))
  have hv : (↑⌊cap X A⌋₊:ℝ) ≤ X := Nat.cast_le.mpr (hd.trans (by nlinarith [Nat.sqrt_le X] : Nat.sqrt X ≤ X))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [ht,hs,hv]

theorem uniform (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ a : ℕ, 0 < a → (a:ℝ) ≤ root X (1/768) →
      ∀ D : ℕ, start X ≤ D → D ≤ X → |bias X a D| ≤ C*tau a/(log X)^A := by
  obtain ⟨B,hb,hB⟩ := GcdUniform.prefix_bound ha
  obtain ⟨C,hc,hC⟩ := tail A
  refine ⟨C+(8*B+8),by positivity,?_⟩
  filter_upwards [hB,hC,start_bound ha,SplitScale.basic] with X hp ht hs hl
  have hg : 0 < log X := by linarith [hl.1]
  intro a hm hu D hd hx
  have hh := GcdHarmonic.compare hl.1 (Nat.succ_pos _) hd hx
    (fun _ h => GcdConv.entry_le X a h) (hp a hm hu)
  rw [bias,GcdConv.moment_eq]
  refine le_trans (abs_sub_le _ (GcdConv.total X a X) _) ?_
  rw [add_mul,add_div]
  refine add_le_add (ht a hm hu) ?_
  rw [abs_sub_comm,GcdConv.harmonic,add_mul,add_div]
  apply le_trans hh
  refine add_le_add (le_of_eq ?_) (hs.trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by norm_num) (tau_one hm)) (by positivity)))
  rw [rpow_add_one hg.ne']
  field_simp
  ring

end

#print axioms tail
#print axioms start_bound
#print axioms uniform
end GoldbachZfcReduction.GcdBias
