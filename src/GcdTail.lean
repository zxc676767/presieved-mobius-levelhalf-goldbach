import GcdEuler
import GcdConv

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdTail
noncomputable section
open Finset Real Filter KernelSupport KernelQuarter SquareScales
open scoped Topology
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

theorem finite {m X : ℕ} (hm : 0 < m) (hx : 0 < X) (s : Finset ℕ)
    (hs : Icc 1 X ⊆ s) :
    |(∑ n ∈ s, GcdKernel.val X m n) - GcdConv.total X m X| ≤
      m * (((exceptional m).card:ℝ)*total^2) / root X (1/4) := by
  change |(∑ n ∈ s, GcdKernel.val X m n) - ∑ n ∈ Icc 1 X, GcdKernel.val X m n| ≤ _
  rw [← sum_sdiff_eq_sub hs,le_div_iff₀ (by unfold root; positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by unfold root; positivity))
  rw [sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (bounded hm (s \ Icc 1 X)) (Nat.cast_nonneg (α:=ℝ) m))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  by_cases h0 : n = 0
  · simp [h0,GcdKernel.val,term]
  have ht : X ≤ n := by
    have h := (mem_sdiff.mp hn).2
    rw [mem_Icc] at h
    omega
  rw [term,← mul_assoc]
  exact mul_le_mul (GcdMass.tailPoint X hm (Nat.pos_of_ne_zero h0)) (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (show (X:ℝ) ≤ n by exact_mod_cast ht) (by norm_num : (0:ℝ) ≤ 1/4)) (by unfold root;positivity) (by positivity)

theorem tail {m X : ℕ} (hm : 0 < m) (hx : 0 < X) :
    |m * LevelHalf.localFactor X m - GcdConv.total X m X| ≤ m * (((exceptional m).card:ℝ)*total^2) / root X (1/4) := by
  have ht : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, GcdKernel.val X m n) atTop (𝓝 (∑' n, GcdKernel.val X m n)) :=
    (GcdEuler.summableNorm X hm).of_norm.hasSum
  rw [GcdEuler.identify X hm] at ht
  apply le_of_tendsto (ht.sub_const (GcdConv.total X m X)).abs
  filter_upwards [eventually_ge_atTop (Icc 1 X)] with s hs
  exact finite hm hx s hs

end

#print axioms finite
#print axioms tail
end GoldbachZfcReduction.GcdTail
