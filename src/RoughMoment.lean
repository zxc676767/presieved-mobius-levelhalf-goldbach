import RoughPrimitive

set_option autoImplicit false
namespace GoldbachZfcReduction.RoughMoment
noncomputable section
open Filter Finset Real UniformTransfer SquareScales BVConductor BVAbel RoughPrimitive
open BVMean (scale_add)
open scoped Classical

theorem nonnegative {f : ℕ → ℝ} {r : ℕ} (h : 0 ≤ f r) : 0 ≤ select f r := by
  unfold select
  split <;> simp [h]

theorem dominated {f : ℕ → ℝ} {r : ℕ} (h : ∀ r, 0 ≤ f r) : select f r ≤ f r := by
  unfold select
  split <;> simp [h]

theorem small {X N : ℕ} {s H : ℝ} (hl : 1 ≤ Real.log X)
    (hd : (N:ℝ) ≤ (Real.log X)^(s+5))
    (hw : ∀ r : ℕ, 0 < r → (r:ℝ) ≤ (Real.log X)^(s+5) →
      select (weight X) r ≤ H * scale X (s+(s+5))) :
    moment (select (weight X)) N ≤ H * scale X s * N := by
  have hp : 0 < Real.log X := by linarith
  calc
    _ ≤ ∑ _r ∈ Icc 1 N, H * scale X s := by
      refine sum_le_sum fun r hr => ?_
      have hr' := (Nat.cast_le.mpr (mem_Icc.mp hr).2).trans hd
      apply (mul_le_mul hr' (hw r (mem_Icc.mp hr).1 hr') (nonnegative (weight_pos _ _) : 0 ≤ select (weight X) r)
        (by positivity)).trans
      rw [mul_left_comm,scale_add hp]
    _ = _ := by simp [mul_comm]

theorem uniform {s : ℝ} (hs : 0 < s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop,
      ∀ Q : ℕ, 1 ≤ Q → (Q:ℝ) ≤ Real.sqrt X/(Real.log X)^(s+5) →
      moment (select (weight X)) Q ≤ B*scale X s*Q := by
  obtain ⟨H,hh,hsw⟩ := RoughPrimitive.maximal (b:=s+(s+5)) (c:=s+5) (by linarith) (by linarith)
  have hc := VaughanMoment.positive
  refine ⟨H+VaughanMoment.C,by positivity,?_⟩
  filter_upwards [hsw,margin ((s+5)+(s+5)) (1/8) (by norm_num),absorb s] with X hw hm hx
  intro Q hq hu
  have hl := hx.2.1
  have hp : 0 < Real.log X := by linarith
  have hz : 0 ≤ scale X s := by unfold scale; positivity
  have hX : 1 ≤ X := by have := hx.1; omega
  by_cases hd : (Q:ℝ) ≤ (log X)^(s+5)
  · exact (small hl hd hw).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hc) hz) (Nat.cast_nonneg _))
  apply le_trans _ ((VaughanMoment.large hs hX hl hq (le_of_not_ge hd) hu (VaughanMoment.margin_cut hX hl hm)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hh) hz) (Nat.cast_nonneg _)))
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (dominated (weight_pos X)) (Nat.cast_nonneg _)

end

#print axioms nonnegative
#print axioms dominated
#print axioms small
#print axioms uniform
end GoldbachZfcReduction.RoughMoment
