import PerronIntegral

set_option autoImplicit false
namespace GoldbachZfcReduction.PerronSharp
noncomputable section
open Complex intervalIntegral MeasureTheory PerronBox PerronWindow PerronSeries PerronIntegral CoprimeKernel Finset Filter

theorem cutoff {M N : ℕ} (hm : N ≤ M) (u T : ℝ) :
    (∑ n ∈ Icc 1 M, coeff n * (if n ≤ N then mass u T else 0)) =
      (ordinary N:ℂ)*mass u T := by
  simp only [mul_ite,mul_zero,← sum_filter,← sum_mul]
  have hf : (Icc 1 M).filter (fun n => n ≤ N) = Icc 1 N := by
    ext n
    simp only [mem_filter,mem_Icc]
    omega
  rw [hf,ordinary,Complex.ofReal_sum]
  simp [coeff]

theorem sharp {N : ℕ} {u T d : ℝ} (hN : 1 ≤ N) (hu : 0 < u) (hu' : u ≤ 1)
    (ht : 2*u ≤ T) (hy : u*Real.log N = 1) (hd : 0 < d) (hs : d ≤ 1/2) :
    |ordinary N| ≤ ‖V (integrand (Real.log N)) u T‖ +
      (180*d+60/(N:ℝ)+30/(T*d)*(16/u)) := by
  have h : ‖V (integrand (Real.log N)) u T - (ordinary N:ℂ)*mass u T‖ ≤
      180*d+60/(N:ℝ)+30/(T*d)*(16/u) := by
    apply le_of_tendsto (((inversion hu hu' N T).sub_const ((ordinary N:ℂ)*mass u T)).norm)
    filter_upwards [eventually_ge_atTop N] with M hm
    rw [← cutoff hm,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum
      (fun n hn => coefficient (mem_Icc.mp hn).1 hN hu ht hy hd hs)).trans ?_)
    rw [sum_add_distrib,← mul_sum]
    have hp : 0 < T := by linarith
    exact add_le_add (cost hN hd hs M) (mul_le_mul_of_nonneg_left
      (total hu hu' M) (by positivity))
  have hb := norm_sub_le_norm_sub_add_norm_sub ((ordinary N:ℂ)*mass u T)
    (V (integrand (Real.log N)) u T) 0
  rw [sub_zero,sub_zero,norm_sub_rev,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hb
  linarith only [h,hb,le_mul_of_one_le_right (abs_nonneg (ordinary N))
    (PerronMass.lower hu (by linarith : 0 < T))]

end

#print axioms cutoff
#print axioms sharp
end GoldbachZfcReduction.PerronSharp
