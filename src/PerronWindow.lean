import PerronEdges
import PerronMass
import Paper7FromOrdinary

set_option autoImplicit false
namespace GoldbachZfcReduction.PerronWindow
noncomputable section
open Complex intervalIntegral MeasureTheory PerronBox Finset

def gap (N n : ℕ) := Real.log N - Real.log n
def window (N M : ℕ) (d : ℝ) := (Icc 1 M).filter fun n => |gap N n| ≤ d

theorem within {n N : ℕ} {d : ℝ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hd : 0 < d) (hs : d ≤ 1/2) (hg : |gap N n| ≤ d) :
    (N:ℝ)*(1-d) ≤ n ∧ (n:ℝ) ≤ N*(1+2*d) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hq : (0:ℝ) < N := by exact_mod_cast hN
  rw [gap,abs_le] at hg
  have hl := Real.exp_le_exp.mpr (show Real.log N + (-d) ≤ Real.log n by linarith)
  have hu := Real.exp_le_exp.mpr (show Real.log n ≤ Real.log N + d by linarith)
  rw [Real.exp_add, Real.exp_log hp,Real.exp_log hq] at hl hu
  refine ⟨(mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-d)]) hq.le).trans hl,
    hu.trans (mul_le_mul_of_nonneg_left ?_ hq.le)⟩
  refine (Real.exp_bound_div_one_sub_of_interval hd.le (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-d)]
  nlinarith

theorem count {N : ℕ} {d : ℝ} (hN : 1 ≤ N) (hd : 0 < d) (hs : d ≤ 1/2) (M : ℕ) :
    ((window N M d).card:ℝ) ≤ 3*d*N+1 := by
  let a := (N:ℝ)*(1-d)
  let b := (N:ℝ)*(1+2*d)
  have hb : 0 ≤ b := by unfold b; positivity
  have hw : window N M d ⊆ Icc ⌈a⌉₊ ⌊b⌋₊ := by
    intro n hn
    obtain ⟨h,hg⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := within (mem_Icc.mp h).1 hN hd hs hg
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr hl,Nat.le_floor hu⟩
  refine (Nat.cast_le.mpr (card_le_card hw)).trans ?_
  rw [Nat.card_Icc]
  rcases le_total ⌈a⌉₊ (⌊b⌋₊+1) with h|h
  · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    have hl := Nat.le_ceil a
    have hu := Nat.floor_le hb
    unfold a b at *
    linarith
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  positivity

theorem cost {N : ℕ} {d : ℝ} (hN : 1 ≤ N) (hd : 0 < d) (hs : d ≤ 1/2) (M : ℕ) :
    (∑ n ∈ Icc 1 M, if |gap N n| ≤ d then 60/(N:ℝ) else 0) ≤ 180*d+60/(N:ℝ) := by
  have hq : (0:ℝ) < N := by exact_mod_cast hN
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (count hN hd hs M) (by positivity : 0 ≤ 60/(N:ℝ))).trans ?_
  exact le_of_eq (by field_simp; ring)

end

#print axioms within
#print axioms count
#print axioms cost
end GoldbachZfcReduction.PerronWindow
