import KernelQuarter
import Mathlib.NumberTheory.EulerProduct.Basic

/- Absolute convergence and a remainder bound before any limiting product. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.KernelSeries
noncomputable section
open Finset Filter CoprimeKernel KernelSupport KernelQuarter SquareScales AnchorHarmonic
open scoped Topology

def value (m n : ℕ) := H m n / (n:ℝ)
def series (m : ℕ) := ∑' n : ℕ, value m n

theorem absolute {m : ℕ} (hm : 0 < m) : Summable (fun n : ℕ => ‖value m n‖) := by
  apply summable_of_sum_le (fun i => norm_nonneg _) (c:=((exceptional m).card:ℝ)*total^2)
  intro s
  apply le_trans _ (bounded hm s)
  refine sum_le_sum fun n _ => ?_
  rw [Real.norm_eq_abs,value,term]
  by_cases hn : n = 0
  · simp [hn]
  exact le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast Nat.pos_of_ne_zero hn) (by norm_num))

theorem finite {m X : ℕ} (hm : 0 < m) (hx : 0 < X) (s : Finset ℕ)
    (hs : Icc 1 X ⊆ s) :
    |(∑ n ∈ s, value m n) - kernelSum m X| ≤
      ((exceptional m).card:ℝ)*total^2 / root X (1/4) := by
  change |(∑ n ∈ s, value m n) - ∑ n ∈ Icc 1 X, value m n| ≤ _
  rw [← sum_sdiff_eq_sub hs,le_div_iff₀ (by unfold root; positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by unfold root; positivity))
  rw [sum_mul]
  apply le_trans _ (bounded hm (s \ Icc 1 X))
  refine sum_le_sum fun n hn => ?_
  by_cases h0 : n = 0
  · simp [h0,value,term]
  have ht : X ≤ n := by
    have h := (mem_sdiff.mp hn).2
    rw [mem_Icc] at h
    omega
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (show (X:ℝ) ≤ n by exact_mod_cast ht) (by norm_num : (0:ℝ) ≤ 1/4)) (abs_nonneg _)

theorem tail {m X : ℕ} (hm : 0 < m) (hx : 0 < X) :
    |series m - kernelSum m X| ≤ ((exceptional m).card:ℝ)*total^2 / root X (1/4) := by
  have ht : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, value m n) atTop (𝓝 (series m)) :=
    (absolute hm).of_norm.hasSum
  apply le_of_tendsto (ht.sub_const (kernelSum m X)).abs
  filter_upwards [eventually_ge_atTop (Icc 1 X)] with s hs
  exact finite hm hx s hs

theorem product {m : ℕ} (hm : 0 < m) :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, ∑' e : ℕ, value m (p^e))
      atTop (𝓝 (series m)) := by
  have hh : (H m).IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  apply EulerProduct.eulerProduct _ _ (absolute hm)
  · simp [value]
  · simp [value,hh.map_one]
  · intro i j h
    rw [value,value,value,hh.map_mul_of_coprime h,Nat.cast_mul,div_mul_div_comm]

end

#print axioms absolute
#print axioms finite
#print axioms tail
#print axioms product
end GoldbachZfcReduction.KernelSeries
