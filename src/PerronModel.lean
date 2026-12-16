import PerronPole

set_option autoImplicit false
namespace GoldbachZfcReduction.PerronModel
noncomputable section
open Complex intervalIntegral MeasureTheory PerronBox PerronPole Filter ZetaCell ZetaApprox Finset

def P (m : ℕ) (z : ℂ) := z * part (1+z) m + (m:ℂ)^(-z)

theorem entire {m : ℕ} (hm : 1 ≤ m) : Differentiable ℂ (P m) := by
  intro z
  apply DifferentiableAt.add
  · apply DifferentiableAt.mul (differentiableAt_id')
    unfold part
    refine DifferentiableAt.sum fun n hn => ?_
    have h : 0 < n := (mem_Icc.mp hn).1
    exact DifferentiableAt.const_cpow (by fun_prop)
      (.inl (by exact_mod_cast (show n ≠ 0 by omega)))
  exact DifferentiableAt.const_cpow (by fun_prop) (.inl (by exact_mod_cast (show m ≠ 0 by omega)))

theorem limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (primitive s) atTop (nhds 0) := by
  have ht : Tendsto (fun m : ℕ => (m:ℂ)^(-s+1)) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine ((tendsto_rpow_neg_atTop (show 0 < s.re-1 by linarith)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [Complex.norm_natCast_cpow_of_pos hm,Complex.add_re,Complex.neg_re,Complex.one_re,
      show -s.re+1 = -(s.re-1) by ring]
    rfl
  simpa [primitive] using ht.div_const (-s+1)

theorem precise {s : ℂ} (hs : 1 < s.re) {m : ℕ} (hm : 1 ≤ m) :
    ‖riemannZeta s - part s m + primitive s m‖ ≤ 2*‖s‖/(m:ℝ) := by
  have hl := (((series hs).sub_const (part s m)).sub
    ((limit hs).sub_const (primitive s m))).norm
  rw [zero_sub,sub_neg_eq_add] at hl
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (telescoping hs hm hn).trans (sub_le_self _ (by positivity))

theorem approx {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : 0 < z.re) :
    ‖D z - P m z‖ ≤ ‖z‖*(2*‖1+z‖/(m:ℝ)) := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have he : D z - P m z = z * (riemannZeta (1+z) - part (1+z) m + primitive (1+z) m) := by
    unfold D P primitive
    rw [show -(1+z)+1 = -z by ring]
    rw [div_neg,mul_add z (_ - _),mul_neg,mul_div_cancel₀ _ hn]
    ring
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_left (precise (by simp [hz]) hm) (norm_nonneg _)

theorem size {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (t : ℝ) :
    ‖pt u t‖ ≤ 1+|t| := by
  refine (norm_add_le (u:ℂ) (t*I)).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hu.le,
    Complex.norm_real,Real.norm_eq_abs]
  linarith

theorem error {u T t : ℝ} {m : ℕ} (hu : 0 < u) (hu' : u ≤ 1) (ht : 2 ≤ T)
    (hv : |t| ≤ T) (hm : T^4 ≤ (m:ℝ)) :
    ‖D (pt u t) - P m (pt u t)‖ ≤ (1+|t|)*(4/T^3) := by
  have hp : 0 < T := by linarith
  have hn : 1 ≤ m := by exact_mod_cast ((one_le_pow₀ (by linarith : 1 ≤ T)).trans hm)
  have hs := size hu hu' t
  have hh : 2 * ‖1+pt u t‖ ≤ 4*T := by
    have h := norm_add_le (1:ℂ) (pt u t)
    rw [norm_one] at h
    linarith
  refine (approx hn (show 0 < (pt u t).re by simp [pt,hu])).trans
    (mul_le_mul hs ?_ (by positivity) (by positivity))
  exact (div_le_div₀ (by positivity) hh (by positivity) hm).trans_eq (by field_simp; ring)

end

#print axioms entire
#print axioms limit
#print axioms precise
#print axioms approx
#print axioms size
#print axioms error
end GoldbachZfcReduction.PerronModel
