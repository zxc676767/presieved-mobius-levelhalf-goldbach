import TwistTail

set_option autoImplicit false
namespace GoldbachZfcReduction.TwistMass
noncomputable section
open Finset Filter ArithmeticFunction TwistCoeffs PerronBox PerronSeries PerronWindow

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def wt (u : ℝ) (n : ℕ) := Real.log n * weight u n

theorem wt_pos (u : ℝ) (n : ℕ) : 0 ≤ wt u n :=
  mul_nonneg (Real.log_natCast_nonneg n) (by unfold weight; positivity)

theorem one_term (n : ℕ) : ‖mang χ n‖ ≤ Real.log n := by
  rw [mang,norm_mul,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
  exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans vonMangoldt_le_log

theorem total_log {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (M : ℕ) :
    ∑ n ∈ Icc 1 M, wt u n ≤ 64/u^2 := by
  rw [show 64/u^2 = (2/u)*(16/(u/2)) by field_simp; ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (total (by positivity : 0 < u/2)
    (by linarith) M) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hp : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
  rw [wt,weight,weight,show -(1+u/2) = u/2 + -(1+u) by ring,Real.rpow_add hp,
    ← mul_assoc,Real.rpow_def_of_pos hp (u/2)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hu]
  linarith [Real.add_one_le_exp (Real.log n * (u/2))]

theorem exp_gap {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (u : ℝ) :
    1/(N:ℝ)*Real.exp ((1+u)*gap N n) = Real.exp (u*Real.log N)*weight u n := by
  rw [← PerronSeries.scale hn,add_mul,one_mul,Real.exp_add,gap,Real.exp_sub,
    Real.exp_log (by exact_mod_cast hN : (0:ℝ) < N),
    Real.exp_log (by exact_mod_cast hn : (0:ℝ) < n)]
  have : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp

theorem term_bound {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) {u : ℝ}
    (hy : u * Real.log N = 1) :
    ‖mang χ n / N‖ * Real.exp ((1+u)*gap N n) ≤ 3*wt u n := by
  rw [norm_div,Complex.norm_natCast,show ‖mang χ n‖/(N:ℝ)=‖mang χ n‖*(1/(N:ℝ)) by ring,mul_assoc,exp_gap hN hn,hy,wt]
  exact (mul_le_mul (one_term χ n) (mul_le_mul_of_nonneg_right
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
    (by unfold weight; positivity : 0 ≤ weight u n)) (by unfold weight; positivity)
    (Real.log_natCast_nonneg n)).trans_eq (by ring)

theorem l_bound {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (t : ℝ) :
    ‖LSeries (mang χ) (1+pt u t)‖ ≤ 64/u^2 := by
  have hs : 1 < (1+pt u t).re := by simp [pt,hu]
  apply le_of_tendsto (TwistTail.series (mang_sum χ hs)).norm
  refine Eventually.of_forall fun M => ?_
  unfold TwistTail.poly
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (total_log hu hu' M))
  intro n hn
  have hp : 0 < n := (mem_Icc.mp hn).1
  rw [norm_mul,
    Complex.norm_natCast_cpow_of_pos hp,show (-(1+pt u t)).re = -(1+u) by simp [pt]]
  exact mul_le_mul_of_nonneg_right (one_term χ n) (by positivity)

theorem coefficient {u T d : ℝ} {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hu : 0 < u) (hu' : u ≤ 1) (ht : 2*(1+u) ≤ T) (hy : u*Real.log N = 1)
    (hd : 0 < d) (hs : d ≤ 1/2) :
    ‖mang χ n / N * V (ker (gap N n)) (1+u) T -
      mang χ n / N * (if n ≤ N then mass (1+u) T else 0)‖ ≤
      (if |gap N n| ≤ d then 60/(N:ℝ) else 0)*Real.log N + 30/(T*d)*wt u n := by
  have ht' : 0 < T := by linarith
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hq : (0:ℝ) < N := by exact_mod_cast hN
  have hg : 0 ≤ gap N n ↔ n ≤ N := by
    rw [gap,sub_nonneg,Real.log_le_log_iff hp hq,Nat.cast_le]
  have h := PerronEdges.kernel (by positivity : 0 < 1+u) ht (gap N n)
  rw [if_congr hg rfl rfl] at h
  rw [← mul_sub,norm_mul]
  have hw := wt_pos u n
  by_cases hnear : |gap N n| ≤ d
  · rw [if_pos hnear]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have h1 := (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ 1+T*|gap N n|
      by linarith [show 0 ≤ T*|gap N n| by positivity])).trans h
    have h2 : (1+u)*gap N n ≤ 1 := by
      nlinarith [(abs_le.mp hnear).2]
    have h3 : 10*Real.exp ((1+u)*gap N n) ≤ 30 := by
      linarith [Real.exp_le_exp.mpr h2,Real.exp_one_lt_d9]
    have h4 : Real.log n ≤ 2 * Real.log N := by
      have h5 := (abs_le.mp hnear).1
      unfold gap at h5
      nlinarith [Real.log_natCast_nonneg N]
    rw [norm_div,Complex.norm_natCast]
    exact (mul_le_mul (div_le_div_of_nonneg_right ((one_term χ n).trans h4) hq.le)
      (h1.trans h3) (norm_nonneg _) (by have := Real.log_natCast_nonneg N; positivity)).trans_eq
      (by ring)
  rw [if_neg hnear,zero_mul,zero_add,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hb : T*d ≤ 1+T*|gap N n| := by nlinarith [lt_of_not_ge hnear]
  rw [mul_assoc,mul_comm _ (T*d)]
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hb
    (norm_nonneg _)).trans h) (norm_nonneg _)).trans ?_
  linarith only [term_bound χ hN hn hy]

end

#print axioms wt_pos
#print axioms one_term
#print axioms total_log
#print axioms exp_gap
#print axioms term_bound
#print axioms l_bound
#print axioms coefficient
end GoldbachZfcReduction.TwistMass
