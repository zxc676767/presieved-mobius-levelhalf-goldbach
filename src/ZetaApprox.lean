import ZetaCell
import DivisorTail

set_option autoImplicit false
namespace GoldbachZfcReduction.ZetaApprox
noncomputable section
open Finset Filter ZetaCell

theorem series {s : ℂ} (hs : 1 < s.re) :
    Tendsto (part s) atTop (nhds (riemannZeta s)) := by
  have h := (Complex.summable_one_div_nat_cpow.mpr hs).hasSum
  rw [← zeta_eq_tsum_one_div_nat_cpow hs] at h
  have he := h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine he.congr' (Eventually.of_forall fun n => ?_)
  change (∑ k ∈ range (n+1), 1/(k:ℂ)^s) = part s n
  simp only [part,Complex.cpow_neg,one_div]
  symm
  refine sum_subset (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)) ?_
  intro k hk hk'
  rw [mem_range] at hk
  rw [mem_Icc] at hk'
  have h0 : k=0 := by omega
  simp [h0,Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs)]

theorem end_bound {s : ℂ} (hs : 1 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖primitive s n‖ ≤ 1/‖s-1‖ := by
  rw [primitive,norm_div,show -s+1 = -(s-1) by ring,norm_neg,
    Complex.norm_natCast_cpow_of_pos hn]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
      (by rw [Complex.neg_re,Complex.sub_re,Complex.one_re]; linarith))
    (norm_nonneg _)

theorem truncation {s : ℂ} (hs : 1 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    ‖riemannZeta s - part s N‖ ≤ 2*‖s‖/(N:ℝ) + 2/‖s-1‖ := by
  apply le_of_tendsto (((series hs).sub_const (part s N)).norm)
  filter_upwards [eventually_ge_atTop N] with m hm
  have hb := telescoping hs hN hm
  have he := (norm_sub_le (primitive s m) (primitive s N)).trans
    (add_le_add (end_bound hs (hN.trans hm)) (end_bound hs hN))
  have ht := norm_sub_le_norm_sub_add_norm_sub (part s m - part s N)
    (primitive s m - primitive s N) 0
  rw [sub_zero,sub_zero] at ht
  have hu := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg s))
    (Nat.cast_nonneg (α:=ℝ) m)
  rw [show (2:ℝ)/‖s-1‖ = 1/‖s-1‖+1/‖s-1‖ by ring]
  linarith only [hb,ht,he,hu]

theorem term {s : ℂ} (hs : 1 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖(n:ℂ)^(-s)‖ ≤ (n:ℝ)⁻¹ := by
  rw [Complex.norm_natCast_cpow_of_pos hn,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    (by rw [Complex.neg_re]; linarith)

theorem head {s : ℂ} (hs : 1 ≤ s.re) (N : ℕ) : ‖part s N‖ ≤ 1 + Real.log N := by
  exact (norm_sum_le _ _).trans
    ((sum_le_sum fun _ hn => term hs (mem_Icc.mp hn).1).trans (DivisorTail.harmonic N))

theorem multiplier {δ : ℝ} (hd : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n) :
    ‖(n:ℂ)^(-(δ:ℂ))-1‖ ≤ δ*Real.log n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have he : (n:ℂ)^(-(δ:ℂ)) = ((Real.exp (Real.log n * (-δ)) : ℝ):ℂ) := by
    rw [← Real.rpow_def_of_pos hp,Complex.ofReal_cpow hp.le]
    push_cast
    rfl
  rw [he,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
  linarith [Real.add_one_le_exp (Real.log n * (-δ))]

theorem variation {δ : ℝ} (hd : 0 ≤ δ) {s : ℂ} (hs : 1 ≤ s.re) {N : ℕ} (hN : 1 ≤ N) :
    ‖part (s+δ) N - part s N‖ ≤ δ*(1+Real.log N)^2 := by
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  rw [part,part,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans
    (b:=(∑ n ∈ Icc 1 N, (n:ℝ)⁻¹)*(δ*Real.log N)) ?_ ?_)
  · rw [sum_mul]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hp,hu⟩ := mem_Icc.mp hn
    have ht : 0 < (n:ℝ) := by exact_mod_cast hp
    rw [neg_add,Complex.cpow_add _ _ (by exact_mod_cast (show n ≠ 0 by omega) : (n:ℂ) ≠ 0),
      ← mul_sub_one,norm_mul]
    exact mul_le_mul (term hs hp)
      ((multiplier hd hp).trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log ht (by exact_mod_cast hu)) hd)) (norm_nonneg _) (by positivity)
  · refine (mul_le_mul_of_nonneg_right (DivisorTail.harmonic N) (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (show Real.log N ≤ 1+Real.log N by linarith) hd) (by positivity : 0 ≤ 1+Real.log N)).trans_eq
      (by ring)

end

#print axioms series
#print axioms end_bound
#print axioms truncation
#print axioms term
#print axioms head
#print axioms multiplier
#print axioms variation
end GoldbachZfcReduction.ZetaApprox
