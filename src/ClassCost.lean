import ClassInversion

set_option autoImplicit false
namespace GoldbachZfcReduction.ClassCost
noncomputable section
open intervalIntegral MeasureTheory Filter Finset PerronBox ClassKernel ArithmeticFunction.vonMangoldt ClassInversion

variable {q : ℕ} (a : ZMod q)

def subtotal (N : ℕ) := ∑ n ∈ Icc 1 N, residueClass a n

theorem single {u y : ℝ} {N : ℕ} (hu : 0 < u) (hy : u*y = 1)
    (hn : 1 ≤ N) (he : y = Real.log N - 1) (n : ℕ) :
    (N:ℝ)*(coeff a u y n * K (y-Real.log n)) ≤
    1944*(if n ∈ Icc 1 N then residueClass a n else 0) := by
  by_cases hz : n = 0
  · simp [hz,coeff]
  have hp : (0:ℝ) < n := by positivity
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have h0 := residueClass_nonneg a n
  have hc := positive a u y n
  by_cases h : |y-Real.log n| ≤ 1
  · obtain ⟨h1,h2⟩ := abs_le.mp h
    have hle : n ≤ N := by
      exact_mod_cast (Real.log_le_log_iff hp hN).mp (by linarith)
    rw [if_pos (mem_Icc.mpr ⟨by omega,hle⟩)]
    have h3 : (N:ℝ) ≤ 9*(n:ℝ) := by
      have hf := Real.exp_le_exp.mpr (show Real.log N ≤ 1+1+Real.log n by linarith)
      rw [Real.exp_log hN,Real.exp_add,Real.exp_log hp,Real.exp_add] at hf
      exact hf.trans (mul_le_mul_of_nonneg_right
        (by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]) hp.le)
    have h4 : Real.exp (u*(y-Real.log n)) ≤ 3 := by
      have hg := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
      apply (Real.exp_le_exp.mpr (show u*(y-Real.log n) ≤ 1 by nlinarith)).trans
      linarith [Real.exp_one_lt_d9]
    have h5 : coeff a u y n ≤ residueClass a n / (n:ℝ)*3 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    apply (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (upper _) hc).trans
      (mul_le_mul_of_nonneg_right h5 (by norm_num))) hN.le).trans
    apply (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ residueClass a n / (n:ℝ)*3*72)).trans
    exact le_of_eq (by field_simp; ring)
  · apply le_trans (mul_nonpos_of_nonneg_of_nonpos hN.le
      (mul_nonpos_of_nonneg_of_nonpos hc (outside (lt_of_not_ge h))))
    split <;> positivity

theorem cost {u y : ℝ} {N : ℕ} (hu : 0 < u) (hy : u*y = 1)
    (hn : 1 ≤ N) (he : y = Real.log N - 1) :
    (N:ℝ) * ClassInversion.integral a u y ≤ 1944 * subtotal a N := by
  apply le_of_tendsto (((expansion a hu y).mul_left (N:ℝ)).tendsto_sum_nat)
  filter_upwards [eventually_ge_atTop (N+1)] with M hM
  apply (sum_le_sum fun n _ => single a hu hy hn he n).trans
  rw [← mul_sum,← sum_filter,subtotal]
  have h : (range M).filter (fun n => n ∈ Icc 1 N) = Icc 1 N := by
    ext n
    simp only [mem_filter,mem_range,mem_Icc]
    omega
  rw [h]

end

#print axioms single
#print axioms cost
end GoldbachZfcReduction.ClassCost
