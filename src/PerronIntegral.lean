import PerronSeries

set_option autoImplicit false
namespace GoldbachZfcReduction.PerronIntegral
noncomputable section
open Complex intervalIntegral MeasureTheory PerronBox PerronWindow PerronSeries Finset Filter

theorem cont {u : ℝ} (hu : 0 < u) (N M : ℕ) :
    Continuous (fun t => piece N M (pt u t)) :=
  continuous_finset_sum _ fun _ _ => continuous_const.mul (cv hu.ne' _)

theorem dom {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (N M : ℕ) (t : ℝ) :
    ‖piece N M (pt u t)‖ ≤ Real.exp (u*Real.log N)/u*(16/u) := by
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (total hu hu' M)
      (by positivity : 0 ≤ Real.exp (u*Real.log N)/u)))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [norm_mul,PerronEdges.modulus]
  have hz : u ≤ ‖pt u t‖ := by simpa [pt,abs_of_pos hu] using abs_re_le_abs (pt u t)
  refine (mul_le_mul (coeff_le n) (div_le_div_of_nonneg_left (Real.exp_pos _).le hu hz)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← mul_div_assoc,scale (mem_Icc.mp hn).1]
  ring

theorem inversion {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (N : ℕ) (T : ℝ) :
    Tendsto (fun M => ∑ n ∈ Icc 1 M, coeff n * V (PerronBox.ker (gap N n)) u T)
      atTop (nhds (V (integrand (Real.log N)) u T)) := by
  have hh : Tendsto (fun M => V (piece N M) u T)
      atTop (nhds (V (integrand (Real.log N)) u T)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.exp (u*Real.log N)/u*(16/u))
    · exact Eventually.of_forall fun M => (cont hu N M).aestronglyMeasurable
    · exact Eventually.of_forall fun M => Eventually.of_forall fun t _ => dom hu hu' N M t
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ => point_limit hu N t
  refine hh.congr' (Eventually.of_forall fun M => ?_)
  unfold V piece
  rw [intervalIntegral.integral_finset_sum]
  · exact sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
  exact fun n _ => (continuous_const.mul (cv hu.ne' (gap N n))).intervalIntegrable _ _

theorem coefficient {u T d : ℝ} {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hu : 0 < u) (ht : 2*u ≤ T) (hy : u*Real.log N = 1)
    (hd : 0 < d) (hs : d ≤ 1/2) :
    ‖coeff n * V (PerronBox.ker (gap N n)) u T -
      coeff n * (if n ≤ N then mass u T else 0)‖ ≤
      (if |gap N n| ≤ d then 60/(N:ℝ) else 0) + 30/(T*d)*weight u n := by
  have ht' : 0 < T := by linarith
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hq : (0:ℝ) < N := by exact_mod_cast hN
  have hg : 0 ≤ gap N n ↔ n ≤ N := by
    rw [gap,sub_nonneg,Real.log_le_log_iff hp hq,Nat.cast_le]
  have h := PerronEdges.kernel hu ht (gap N n)
  rw [if_congr hg rfl rfl] at h
  rw [← mul_sub,norm_mul]
  have hw : 0 ≤ weight u n := by unfold weight; positivity
  have he : Real.exp (u*Real.log N) ≤ 3 := by rw [hy]; linarith [Real.exp_one_lt_d9]
  by_cases hnear : |gap N n| ≤ d
  · rw [if_pos hnear]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hb := (within hn hN hd hs hnear).1
    have h1 := (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ 1+T*|gap N n|
      by linarith [show 0 ≤ T*|gap N n| by positivity])).trans h
    have h2 : u*gap N n ≤ u*Real.log N :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (Real.log_nonneg (by exact_mod_cast hn))) hu.le
    have h3 : 10*Real.exp (u*gap N n) ≤ 30 := by linarith [Real.exp_le_exp.mpr h2]
    refine (mul_le_mul (coeff_le n) (h1.trans h3) (norm_nonneg _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hp hq]
    nlinarith
  · rw [if_neg hnear,zero_add,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have hb : T*d ≤ 1+T*|gap N n| := by nlinarith [lt_of_not_ge hnear]
    rw [mul_assoc,mul_comm _ (T*d)]
    refine (mul_le_mul (coeff_le n) ((mul_le_mul_of_nonneg_right hb
      (norm_nonneg _)).trans h) (by positivity) (by positivity)).trans ?_
    rw [mul_left_comm,scale hn N u]
    linarith [mul_le_mul_of_nonneg_right he hw]

end

#print axioms cont
#print axioms dom
#print axioms inversion
#print axioms coefficient
end GoldbachZfcReduction.PerronIntegral
