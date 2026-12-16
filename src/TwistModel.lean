import TwistTail

set_option autoImplicit false
namespace GoldbachZfcReduction.TwistModel
noncomputable section
open Finset Filter DirichletCharacter TwistCoeffs TwistTail PerronBox

variable {q m : ℕ} {T L r u x t : ℝ} (χ : DirichletCharacter ℂ q)

theorem entire (a : ℕ → ℂ) (m : ℕ) : Differentiable ℂ (fun z => poly a (1+z) m) := by
  intro z
  unfold poly
  refine DifferentiableAt.sum fun n hn => DifferentiableAt.mul (by fun_prop) ?_
  exact DifferentiableAt.const_cpow (by fun_prop)
    (.inl (by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hn).1)))

theorem term_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖bare χ n * (n:ℂ)^(-s)‖ ≤ (n:ℝ)⁻¹ := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
    (ZetaApprox.term hs hn)

theorem head (m : ℕ) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖poly (bare χ) s m‖ ≤ 1+Real.log m :=
  (norm_sum_le _ _).trans ((sum_le_sum (fun _ hn => term_le χ (mem_Icc.mp hn).1 hs)).trans
    (DivisorTail.harmonic m))

theorem axis (hu : 0 < u) (hu' : u ≤ 1) :
    ‖LSeries (bare χ) (1+u)‖ ≤ 16/u := by
  apply le_of_tendsto (series (bare_sum χ (by simp [hu] : 1 < (1+(u:ℂ)).re))).norm
  refine Eventually.of_forall fun M => (norm_sum_le _ _).trans
    ((sum_le_sum ?_).trans (PerronSeries.total hu hu' M))
  intro n hn
  rw [norm_mul,Complex.norm_natCast_cpow_of_pos (mem_Icc.mp hn).1,Complex.neg_re,
    Complex.add_re,Complex.one_re,Complex.ofReal_re]
  exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)

theorem log_cap (hw : L = 1+Real.log m) {n : ℕ} (hn : n ∈ Icc 1 m) : Real.log n ≤ L := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  exact (Real.log_le_log (by exact_mod_cast ha : (0:ℝ) < n)
    (by exact_mod_cast hb : (n:ℝ) ≤ m)).trans (by linarith)

theorem variation (hr : 0 < r) (hw : L = 1+Real.log m) (hL : r*L ≤ 1) (hu : u ≤ r)
    (hx : x ∈ Set.Icc (-r) u) (t : ℝ) :
    ‖poly (bare χ) (1+pt u t) m - poly (bare χ) (1+pt x t) m‖ ≤ 6*r*L^2 := by
  have hl : 0 < L := by linarith [Real.log_natCast_nonneg m]
  have hj : ∑ n ∈ Icc 1 m, (n:ℝ)⁻¹ ≤ L := by rw [hw]; exact DivisorTail.harmonic m
  unfold poly
  rw [← sum_sub_distrib,show 6*r*L^2 = (6*r*L)*L by ring]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 6*r*L)))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [← mul_sub,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (show ‖bare χ n‖ ≤ 1 from χ.norm_le_one _)).trans
  rw [PerronShift.factor (mem_Icc.mp hn).1,PerronShift.factor (mem_Icc.mp hn).1,
    ← mul_sub,norm_mul,norm_inv,Complex.norm_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (PerronShift.horizontal (mem_Icc.mp hn).1 hr (log_cap hw hn) hL hu hx t) (by positivity)

theorem numerator (hr : 0 < r) (hw : L = 1+Real.log m) (hL : r*L ≤ 1)
    (hx : -r ≤ x) (t : ℝ) : ‖poly (logs χ) (1+pt x t) m‖ ≤ 3*L^2 := by
  have hl : 0 < L := by linarith [Real.log_natCast_nonneg m]
  have hj : ∑ n ∈ Icc 1 m, (n:ℝ)⁻¹ ≤ L := by rw [hw]; exact DivisorTail.harmonic m
  refine (norm_sum_le _ _).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 3*L)).trans_eq (by ring)))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have he := log_cap hw hn
  have hp := PerronShift.power (mem_Icc.mp hn).1
    ((mul_le_mul_of_nonneg_left he hr.le).trans hL) hx t
  rw [logs,PerronShift.factor (mem_Icc.mp hn).1,norm_mul,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg n),norm_inv,Complex.norm_natCast]
  exact (mul_le_mul ((mul_le_of_le_one_left (Real.log_natCast_nonneg n)
    (χ.norm_le_one _)).trans he) (mul_le_mul_of_nonneg_left hp (by positivity))
    (by positivity) hl.le).trans_eq (by ring)

structure Range (m : ℕ) (T L : ℝ) : Prop where
  big : 1024 ≤ L
  height : L^22 ≤ T
  length : T^10 ≤ (m:ℝ)
  width : L = 1+Real.log m

variable (h : Range m T L)
include h

theorem high : 1024 ≤ T := h.big.trans ((le_self_pow₀ (by linarith [h.big] : 1 ≤ L)
  (by decide)).trans h.height)

theorem small {a : ℕ → ℂ} (ha : Budget q a) (hq : (q:ℝ) ≤ T)
    (hu : 0 < u) (hu' : u ≤ 1) (ht : |t| ≤ 2*T)
    (hs : LSeriesSummable a (1+pt u t)) :
    ‖LSeries a (1+pt u t) - poly a (1+pt u t) m‖ ≤ 1/T^6 := by
  have hT : 1024 ≤ T := high h
  have hp : 0 < T := by linarith
  have hm : 1 ≤ m := by exact_mod_cast (one_le_pow₀ (by linarith : 1 ≤ T)).trans h.length
  have hl : L ≤ T := (le_self_pow₀ (by linarith [h.big] : 1 ≤ L) (by decide)).trans h.height
  have hz : 1+‖1+pt u t‖ ≤ 4*T := by
    have he := norm_add_le (1:ℂ) (pt u t)
    rw [norm_one] at he
    linarith [PerronModel.size hu hu' t]
  refine (truncation ha (by simp [pt,hu]) hs hm).trans ?_
  unfold tail
  rw [← mul_div_assoc]
  have hw : 2+Real.log m ≤ 2*T := by linarith [h.width]
  have hn := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 4))
    hz (by positivity) (by positivity)) hw (by linarith [Real.log_natCast_nonneg m]) (by positivity)
  refine (div_le_div₀ (by positivity) hn (by positivity) h.length).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (show 32 ≤ T by linarith) (pow_nonneg hp.le 9)]

end

#print axioms entire
#print axioms term_le
#print axioms head
#print axioms axis
#print axioms log_cap
#print axioms variation
#print axioms numerator
#print axioms high
#print axioms small
end GoldbachZfcReduction.TwistModel
