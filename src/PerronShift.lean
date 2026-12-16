import PerronModel

set_option autoImplicit false
namespace GoldbachZfcReduction.PerronShift
noncomputable section
open Complex intervalIntegral MeasureTheory PerronBox PerronModel ZetaCell ZetaApprox Finset

theorem power {n : ℕ} {r x : ℝ} (hn : 1 ≤ n) (hr : r*Real.log n ≤ 1)
    (hx : -r ≤ x) (t : ℝ) : ‖(n:ℂ)^(-pt x t)‖ ≤ 3 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [Complex.norm_natCast_cpow_of_pos hn,Real.rpow_def_of_pos hp,Complex.neg_re]
  have h : Real.log n * -(pt x t).re ≤ 1 := by
    simp [pt]
    nlinarith
  exact (Real.exp_le_exp.mpr h).trans (by linarith [Real.exp_one_lt_d9])

theorem horizontal {n : ℕ} {r x u L : ℝ} (hn : 1 ≤ n) (hr : 0 < r)
    (hl : Real.log n ≤ L) (hL : r*L ≤ 1) (hu : u ≤ r) (hx : x ∈ Set.Icc (-r) u) (t : ℝ) :
    ‖(n:ℂ)^(-pt u t) - (n:ℂ)^(-pt x t)‖ ≤ 6*r*L := by
  have hp : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [show -pt u t = -pt x t + -((u-x:ℝ):ℂ) by unfold pt; push_cast; ring,
    Complex.cpow_add _ _ hn',← mul_sub_one,norm_mul]
  have hw := power hn ((mul_le_mul_of_nonneg_left hl hr.le).trans hL) hx.1 t
  refine (mul_le_mul hw (multiplier (sub_nonneg.mpr hx.2) hn) (norm_nonneg _) (by norm_num)).trans ?_
  have h := mul_le_mul (show u-x ≤ 2*r by linarith [hx.1]) hl hp (by positivity)
  linarith

theorem factor {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (n:ℂ)^(-(1+z)) = (n:ℂ)⁻¹ * (n:ℂ)^(-z) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [neg_add,Complex.cpow_add _ _ hn',Complex.cpow_neg,Complex.cpow_one]

theorem sums {m : ℕ} {r x u L : ℝ} (hm : 1 ≤ m) (hr : 0 < r)
    (hl : L = 1+Real.log m) (hL : r*L ≤ 1) (hu : u ≤ r)
    (hx : x ∈ Set.Icc (-r) u) (t : ℝ) :
    ‖part (1+pt x t) m‖ ≤ 3*L ∧
    ‖part (1+pt u t) m - part (1+pt x t) m‖ ≤ 6*r*L^2 := by
  have h0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hp : 0 < L := by linarith
  have hh : ∀ n ∈ Icc 1 m, Real.log n ≤ L := by
    intro n hn
    obtain ⟨ha,hb⟩ := mem_Icc.mp hn
    exact (Real.log_le_log (by exact_mod_cast ha : (0:ℝ) < n)
      (by exact_mod_cast hb : (n:ℝ) ≤ m)).trans (by linarith)
  have hj : ∑ n ∈ Icc 1 m, (n:ℝ)⁻¹ ≤ L := by rw [hl]; exact DivisorTail.harmonic m
  constructor
  · refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 3)))
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    rw [factor (mem_Icc.mp hn).1,norm_mul,norm_inv,Complex.norm_natCast,mul_comm]
    exact mul_le_mul_of_nonneg_right (power (mem_Icc.mp hn).1
      ((mul_le_mul_of_nonneg_left (hh n hn) hr.le).trans hL) hx.1 t) (by positivity)
  unfold part
  rw [← sum_sub_distrib,show 6*r*L^2 = (6*r*L)*L by ring]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 6*r*L)))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [factor (mem_Icc.mp hn).1,factor (mem_Icc.mp hn).1,← mul_sub,norm_mul,
    norm_inv,Complex.norm_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_right (horizontal (mem_Icc.mp hn).1 hr (hh n hn) hL hu hx t)
    (by positivity)

theorem variation {m : ℕ} {r x u L : ℝ} (hm : 1 ≤ m) (hr : 0 < r)
    (hl : L = 1+Real.log m) (hL : r*L ≤ 1) (hu : 0 < u) (hu' : u ≤ 1) (hu'' : u ≤ r)
    (hx : x ∈ Set.Icc (-r) u) (t : ℝ) :
    ‖P m (pt u t) - P m (pt x t)‖ ≤ (1+|t|)*(18*r*L^2) := by
  obtain ⟨ha,hb⟩ := sums hm hr hl hL hu'' hx t
  have hc := horizontal hm hr (by linarith : Real.log m ≤ L) hL hu'' hx t
  have hd : ‖pt u t - pt x t‖ ≤ 2*r := by
    rw [pt,pt,add_sub_add_right_eq_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      _root_.abs_of_nonneg (sub_nonneg.mpr hx.2)]
    linarith [hx.1]
  have he : ∀ a b c d e f : ℂ, a*b+e-(c*d+f) = a*(b-d)+(a-c)*d+(e-f) :=
    fun _ _ _ _ _ _ => by ring
  unfold P
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (c := (1+|t|)*(6*r*L^2)+(2*r)*(3*L)) ?_) hc).trans ?_)
  · rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (size hu hu' t) hb (norm_nonneg _) (by positivity))
      (mul_le_mul hd ha (norm_nonneg _) (by positivity))
  have h1 : 1 ≤ L := by linarith [Real.log_nonneg (by exact_mod_cast hm : (1:ℝ) ≤ m)]
  have h2 : L ≤ L^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h2 hr.le,
    show 0 ≤ |t| *r*L^2 by positivity]

end

#print axioms power
#print axioms horizontal
#print axioms factor
#print axioms sums
#print axioms variation
end GoldbachZfcReduction.PerronShift
