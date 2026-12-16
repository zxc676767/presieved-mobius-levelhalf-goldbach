import ZetaStrip

set_option autoImplicit false
namespace GoldbachZfcReduction.ZetaBarrier
noncomputable section
open ZetaCell ZetaApprox ZetaStrip

/-- Work at horizontal separation L^(-13). No term depends inversely on u. -/
theorem lower {N : ℕ} {u y L : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hL : L = 1 + Real.log N) (hl : 64 ≤ L)
    (hy : 32 * L^11 ≤ |y|) (hn : |y|^2 ≤ (N:ℝ)) :
    1/(32*L^10) ≤ ‖riemannZeta (line u y)‖ := by
  have h0 : 0 < L := by linarith
  have hp : (1:ℝ) ≤ L^11 := one_le_pow₀ (by linarith)
  have ht : 3 ≤ |y| := by linarith
  have hh : 24/|y| ≤ 1/L^11 := by
    rw [div_le_div_iff₀ (by linarith : 0 < |y|) (by positivity)]
    linarith
  let δ := 1/L^13
  have hd : 0 < δ := by unfold δ; positivity
  have hs : δ ≤ 1 := by
    unfold δ
    exact div_le_self zero_le_one (one_le_pow₀ (by linarith))
  have hac := ZetaStrip.comparison hu hu' hd hs ht hn
  rw [← hL,show δ*L^2 = 1/L^11 by unfold δ; field_simp; ring] at hac
  have hm : 1/L^11 + 1/L^11 ≤ 1/(32*L^10) := by
    rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_right hl (pow_nonneg h0.le 10) using 1 <;> ring
  have hr := add_pos hu hd
  have ha : ‖riemannZeta (1+((u+δ:ℝ):ℂ))‖ ≤ 16*L^13 := by
    refine (axis hr (by linarith)).trans ?_
    refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 16) hd
      (show δ ≤ u+δ by linarith)).trans_eq ?_
    unfold δ
    field_simp
  have hb : ‖riemannZeta (line (u+δ) (2*y))‖ ≤ 2*L := by
    have h1 := approx hr (by linarith) ht hn (y:=2*y)
      (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith)
      (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)])
    have h2 := head (s:=line (u+δ) (2*y)) (by simp [line,hr.le]) N
    have h3 := norm_sub_le_norm_sub_add_norm_sub (riemannZeta (line (u+δ) (2*y)))
      (part (line (u+δ) (2*y)) N) 0
    rw [sub_zero,sub_zero] at h3
    have h4 : 12/|y| ≤ 4 := by rw [div_le_iff₀ (by linarith : 0 < |y|)]; linarith
    linarith
  by_contra! hbad
  have hsmall : ‖riemannZeta (line (u+δ) y)‖ ≤ 1/(16*L^10) := by
    rw [show 1/(16*L^10)=1/(32*L^10)+1/(32*L^10) by ring]
    linarith only [hac,hbad,hm,hh]
  have hh' : (1:ℝ) ≤ (16*L^13)^3 * (1/(16*L^10))^4 * (2*L) :=
    (product hr y).trans (mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 3)
        (pow_le_pow_left₀ (norm_nonneg _) hsmall 4) (by positivity) (by positivity))
      hb (by positivity) (by positivity))
  have hnum : (16*L^13)^3 * (1/(16*L^10))^4 * (2*L) = 1/8 := by
    field_simp
    ring
  linarith only [hh',hnum]

theorem mobius {N : ℕ} {u y L : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hL : L = 1 + Real.log N) (hl : 64 ≤ L)
    (hy : 32 * L^11 ≤ |y|) (hn : |y|^2 ≤ (N:ℝ)) :
    ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (line u y)‖ ≤ 32*L^10 := by
  have hv := lower hu hu' hL hl hy hn
  have h0 : 0 < L := by linarith
  have hpos : 0 < ‖riemannZeta (line u y)‖ := lt_of_lt_of_le (by positivity) hv
  have hs : 1 < (line u y).re := by simp [line,hu]
  have he := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at he
  have ht := congrArg norm he
  rw [norm_mul,norm_one] at ht
  apply le_of_mul_le_mul_left _ hpos
  change ‖riemannZeta (line u y)‖ * ‖_‖ ≤ _
  rw [ht]
  exact (div_le_iff₀ (by positivity)).mp hv

end

#print axioms lower
#print axioms mobius
end GoldbachZfcReduction.ZetaBarrier
