import PairSingle

set_option autoImplicit false
namespace GoldbachZfcReduction.PairMesh
noncomputable section
open Finset Real Filter LineFlip SplitScale RoughLevels
open scoped Classical

def gap (X : ℕ) := ⌊(X:ℝ)/(log X)^4⌋₊+1

theorem round {X t : ℕ} (hl : 1 ≤ log X) (ht : t ≤ X) :
    ∃ k ≤ ⌊(log X)^4⌋₊, gap X*k ≤ t ∧ (↑(t-gap X*k):ℝ) ≤ X/(log X)^4 := by
  have hp : 0 < log X := by linarith
  let k := t / gap X
  have he : gap X*k ≤ t := Nat.mul_div_le _ _
  refine ⟨k,?_,he,?_⟩
  · apply Nat.le_floor
    have hx : (0:ℝ) < gap X := by unfold gap;positivity
    apply le_of_mul_le_mul_left _ hx
    have ht' : (gap X:ℝ)*k ≤ X := by exact_mod_cast he.trans ht
    exact ht'.trans ((div_lt_iff₀ (by positivity : 0 < (log X)^4)).mp
      (show (X:ℝ)/(log X)^4 < gap X by
        rw [gap,Nat.cast_add,Nat.cast_one]
        exact Nat.lt_floor_add_one _)).le
  · have hm := Nat.mod_lt t (show 0 < gap X by unfold gap;omega)
    have hu : t % gap X + gap X * k = t := Nat.mod_add_div _ _
    have he' : t - gap X * k = t % gap X := by omega
    rw [he']
    apply le_trans _ (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)/(log X)^4))
    exact_mod_cast Nat.le_of_lt_succ hm

theorem sizes : ∀ᶠ X : ℕ in atTop, ∀ Y r, r ∈ rows X Y (pivot X) (limit X 1) →
    (↑(r.1*r.2):ℝ) ≤ X/(log X)^4 := by
  filter_upwards [LineBudget.window,SplitGap.grows 4] with X hw hg
  intro Y r hr
  have hp : 0 < log X := by linarith [hw.1]
  rw [show (log X)^(4:ℝ) = (log X)^4 by norm_cast] at hg
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (r.1*r.2))).trans
  exact_mod_cast hw.2.2.2.2 Y r hr

end

#print axioms round
#print axioms sizes
end GoldbachZfcReduction.PairMesh
