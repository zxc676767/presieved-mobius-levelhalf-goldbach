import DivisorTail

set_option autoImplicit false
namespace GoldbachZfcReduction.RootReciprocal
noncomputable section
open Finset Real Filter DivisorTail
open scoped Classical

variable {H M X : ℕ}

theorem sharp (hh : 0 < H) (hm : H ≤ M) :
    (∑ a ∈ Ioc H M, 1/(a:ℝ)^2) + 1/(M:ℝ) ≤ 1/(H:ℝ) := by
  induction M,hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : (0:ℝ) < n := by exact_mod_cast hh.trans_le hn
    have hv : (1:ℝ)/(n+1)^2 + 1/(n+1) ≤ 1/n := by
      have hn1 : 0 < (n:ℝ)+1 := by positivity
      calc
        _ ≤ 1/((n:ℝ)*(n+1)) + 1/(n+1) := by
          exact add_le_add (one_div_le_one_div_of_le (by positivity) (by nlinarith)) le_rfl
        _ = 1/n := by field_simp; ring
    rw [sum_Ioc_succ_top hn,Nat.cast_succ]
    linarith only [ih,hv]

theorem tail (hh : 0 < H) (X : ℕ) :
    (∑ a ∈ Ioc H X, 1/(a:ℝ)^2) ≤ 1/(H:ℝ) := by
  rcases le_total H X with h|h
  · exact (le_add_of_nonneg_right (by positivity)).trans (sharp hh h)
  rw [Ioc_eq_empty_of_le h,sum_empty]
  positivity

theorem total (X : ℕ) : (∑ a ∈ Icc 1 X, 1/(a:ℝ)^2) ≤ 2 := by
  rw [← Nat.Ico_succ_right]
  simpa using telescoping le_rfl (Nat.succ_pos X)

theorem harmonic (hl : 1 ≤ log X) {B : ℕ} (hb : B ≤ X) (u : ℕ) :
    (∑ b ∈ Ioc u B, (b:ℝ)⁻¹) ≤ 2*log X := by
  apply le_trans _ ((DivisorTail.harmonic X).trans (by linarith : 1+log X ≤ 2*log X))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => by positivity)
  intro b h
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp h
  exact mem_Icc.mpr ⟨Nat.zero_lt_of_lt h₁,h₂.trans hb⟩

end

#print axioms sharp
#print axioms tail
#print axioms total
#print axioms harmonic
end GoldbachZfcReduction.RootReciprocal
