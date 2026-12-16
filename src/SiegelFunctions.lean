import SiegelDisc
import SiegelAbel

set_option autoImplicit false
namespace GoldbachZfcReduction.SiegelSign
noncomputable section
open Complex Filter Metric SiegelTaylor
open scoped ComplexOrder Topology

structure Positive (G : ℂ → ℂ) (a : ℕ → ℂ) : Prop where
  entire : Differentiable ℂ G
  nonneg : 0 ≤ a
  one : a 1 = 1
  conv : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s
  eq : ∀ s : ℂ, 1 < s.re → G s = (s-1)*LSeries a s

variable {G : ℂ → ℂ} {a : ℕ → ℂ} (h : Positive G a)
include h

theorem regular : Differentiable ℂ (dslope G 1) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr h.entire.differentiableOn)

theorem decomp : half.EqOn (LSeries a) (dslope G 1 + pole (G 1)) := by
  intro s hs
  change 1 < s.re at hs
  have hn : s-1 ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e,one_re] at hs
    exact lt_irrefl _ hs
  have he := sub_smul_dslope G 1 s
  rw [smul_eq_mul,h.eq s hs] at he
  rw [Pi.add_apply,pole]
  apply mul_left_cancel₀ hn
  rw [mul_add,he,mul_left_comm _ (G 1),mul_inv_cancel₀ hn,mul_one,sub_add_cancel]

theorem center : 1 ≤ (LSeries a 2).re := by
  have hs : Summable (LSeries.term a 2) := h.conv 2 (by norm_num)
  have hp (n : ℕ) : 0 ≤ LSeries.term a 2 n := by
    simpa using LSeries.term_nonneg (h.nonneg n) (2:ℝ)
  have he := sum_le_tsum {1} (fun n _ => hp n) hs
  simp only [Finset.sum_singleton,LSeries.term,one_ne_zero,if_false,h.one,
    Nat.cast_one,one_cpow,div_one] at he
  exact (Complex.le_def.mp he).1

theorem alt (n : ℕ) : 0 ≤ coeff (LSeries a) n := by
  have hs := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (f:=a) (x:=1) (fun y hy => h.conv _ (by simpa using hy))
  have he := LSeries.iteratedDeriv_alternating h.nonneg
    (hs.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num : (1:ℝ) < 2))) n
  rw [Complex.ofReal_ofNat] at he
  have hn : (0:ℂ) ≤ (n.factorial:ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.zero_le_real]
    positivity
  exact mul_nonneg hn he

theorem residue : 0 ≤ G 1 := by
  have hc : Continuous (fun x : ℝ => G x) := h.entire.continuous.comp Complex.continuous_ofReal
  have he := hc.continuousAt (x:=1) |>.continuousWithinAt (s:=Set.Ioi 1)
  simp only [ContinuousWithinAt,ofReal_one] at he
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 1 < x := hx
  rw [h.eq x (by simpa using hx')]
  refine mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hx'.le)) ?_
  exact tsum_nonneg fun n => LSeries.term_nonneg (h.nonneg n) _

theorem real_axis (x : ℝ) : (G x).im = 0 := by
  have h1 := (Complex.nonneg_iff.mp (residue h)).2.symm
  have he (n : ℕ) : (coeff (dslope G 1) n).im = 0 := by
    have hc := (Complex.nonneg_iff.mp (alt h n)).2
    rw [add_pole (regular h) _ (decomp h),add_im,h1,add_zero] at hc
    exact hc.symm
  have hh : HasSum (fun n => coeff (dslope G 1) n * ((2-x:ℝ):ℂ)^n) (dslope G 1 x) := by
    convert hasSum_taylorSeries_of_entire (regular h) 2 (x:ℂ) using 1
    funext n
    rw [coeff,smul_eq_mul,smul_eq_mul,show (x:ℂ)-2 = -1*((2-x:ℝ):ℂ) by push_cast; ring,mul_pow]
    ring
  have hw := Complex.hasSum_im hh
  simp only [← ofReal_pow,mul_im,ofReal_im,he,mul_zero,zero_mul,add_zero] at hw
  have hj : (dslope G 1 x).im = 0 := by simpa using hw.tsum_eq.symm
  have h2 := congrArg Complex.im (sub_smul_dslope G 1 (x:ℂ))
  simp only [smul_eq_mul,mul_im,hj,mul_zero,sub_im,ofReal_im,one_im,sub_zero,zero_mul,add_zero,h1] at h2
  exact h2.symm

theorem neg {k : ℕ} {d M D : ℝ} (hk : k ≠ 0) (hd : 0 < d) (hD : 0 < D)
    (hD1 : D ≤ 1/4) (hD2 : D ≤ d/4) (hD3 : D ≤ (1-(1+d)/(1+2*d))/4)
    (hw : (1+2*d)^(k+1) ≤ 3/2) (hM : 1 ≤ M)
    (hb : ∀ z ∈ sphere (2:ℂ) (3/2), ‖dslope G 1 z‖ ≤ M)
    (hsmall : ‖G 1‖^k*M ≤ D^(k+1)) :
    (G ((1-d:ℝ):ℂ)).re < 0 := by
  have he := SiegelGrowth.positive (regular h) hb (decomp h)
    (fun n => (Complex.nonneg_iff.mp (alt h n)).1) (center h) hM hd hD hD1 hD2 hD3 hw hk hsmall
  rw [show (2:ℂ)-((1+d:ℝ):ℂ) = ((1-d:ℝ):ℂ) by push_cast; ring,div_lt_iff₀ hd] at he
  have ht := congrArg Complex.re (sub_smul_dslope G 1 ((1-d:ℝ):ℂ))
  simp only [smul_eq_mul,mul_re,sub_re,ofReal_re,one_re,sub_im,ofReal_im,one_im,
    sub_zero,zero_mul] at ht
  linarith only [he,ht,show (G 1).re ≤ ‖G 1‖ from re_le_abs _]

end

#print axioms regular
#print axioms decomp
#print axioms center
#print axioms alt
#print axioms residue
#print axioms real_axis
#print axioms neg
end GoldbachZfcReduction.SiegelSign

set_option autoImplicit false
namespace GoldbachZfcReduction.SiegelProducts
noncomputable section
open DirichletCharacter Paper7Siegel SiegelSign SiegelAbel TwistCoeffs Metric
open scoped ComplexOrder

def Z := LFunctionTrivChar₁ 1

theorem Z_one : Z 1 = 1 := by simp [Z,LFunctionTrivChar₁]

theorem Z_right {s : ℂ} (hs : 1 < s.re) : Z s = (s-1)*riemannZeta s := by
  have hn : s ≠ 1 := by intro he; rw [he,Complex.one_re] at hs; exact lt_irrefl _ hs
  rw [Z,LFunctionTrivChar₁,Function.update_of_ne hn,LFunctionTrivChar,LFunction_modOne_eq]

theorem bound_Z : ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, ‖z-2‖ ≤ 3/2 → ‖Z z‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (2:ℂ) (3/2)).exists_bound_of_continuousOn
    (show ContinuousOn Z _ from (differentiable_LFunctionTrivChar₁ 1).continuous.continuousOn)
  exact ⟨max 1 C, le_max_left _ _,fun z hz =>
    (hC z (by rw [mem_closedBall,dist_eq_norm]; exact hz)).trans (le_max_right _ _)⟩

variable {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)

def single (s : ℂ) := Z s * LFunction χ s
def doubleL (s : ℂ) := single χ s * (LFunction ψ s * LFunction (mix χ ψ) s)

theorem one : single χ 1 = LFunction χ 1 := by rw [single,Z_one,one_mul]

theorem good (hc : Target χ) : Positive (single χ) χ.zetaMul := by
  refine ⟨(differentiable_LFunctionTrivChar₁ 1).mul
    (differentiable_LFunction (ne_one χ hc)),zetaMul_nonneg hc.2.2.2.2,
    χ.isMultiplicative_zetaMul.1,fun s hs => χ.LSeriesSummable_zetaMul hs,?_⟩
  intro s hs
  rw [single,Z_right hs,LFunction_eq_LSeries χ hs,← SiegelPair.zconv,
    LSeries_convolution' (LSeriesSummable_one_iff.mpr hs) (bare_sum χ hs),
    LSeries_one_eq_riemannZeta hs,mul_assoc]
  rfl

theorem good_pair (hc : Target χ) (hp : Target ψ) (hn : q ≠ r) :
    Positive (doubleL χ ψ) (SiegelPair.pair χ ψ) := by
  refine ⟨(good χ hc).entire.mul ((differentiable_LFunction (ne_one ψ hp)).mul
    (differentiable_LFunction (mix_ne χ ψ hc hp hn))),
    SiegelPair.nonneg χ ψ hc.2.2.2.2 hp.2.2.2.2,(SiegelPair.mult χ ψ).1,
    fun s hs => SiegelPair.summable χ ψ hs,?_⟩
  intro s hs
  rw [doubleL,single,Z_right hs,LFunction_eq_LSeries χ hs,
    LFunction_eq_LSeries ψ hs,LFunction_eq_LSeries (mix χ ψ) hs,SiegelPair.product χ ψ hs,
    ← mix_apply χ ψ hp]
  simp only [mul_assoc]
  rfl

theorem slope_bound {G : ℂ → ℂ} {C : ℝ} (hb : ∀ z : ℂ, ‖z-2‖ ≤ 3/2 → ‖G z‖ ≤ C)
    (z : ℂ) (hz : z ∈ sphere (2:ℂ) (3/2)) : ‖dslope G 1 z‖ ≤ 4*C := by
  rw [mem_sphere,dist_eq_norm] at hz
  have h1 := hb 1 (by rw [show (1:ℂ)-2 = -1 by norm_num,norm_neg,norm_one]; norm_num)
  have hd := norm_sub_le_norm_sub_add_norm_sub z 1 2
  have ha : ‖(1:ℂ)-2‖ = 1 := by rw [show (1:ℂ)-2 = -1 by norm_num,norm_neg,norm_one]
  have he : 1/2 ≤ ‖z-1‖ := by linarith
  have hf := congrArg norm (sub_smul_dslope G 1 z)
  rw [smul_eq_mul,norm_mul] at hf
  linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg (dslope G 1 z)),
    hf,norm_sub_le (G z) (G 1),hb z hz.le,h1]

theorem growth_single :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, Target χ →
      ∀ z ∈ sphere (2:ℂ) (3/2), ‖dslope (single χ) 1 z‖ ≤ C*(q:ℝ)^2 := by
  obtain ⟨C,hc,hC⟩ := bound_Z
  have h0 : 0 ≤ ZeroAbel.K := tsum_nonneg ZeroAbel.p_nonneg
  have hc0 : 0 < C := by linarith
  refine ⟨max 1 (4*C*(4*ZeroAbel.K)),le_max_left _ _,?_⟩
  intro q _ χ hχ z hz
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hd : ∀ w : ℂ, ‖w-2‖ ≤ 3/2 → ‖single χ w‖ ≤ C*(4*ZeroAbel.K*q) := by
    intro w hw
    rw [single,norm_mul]
    exact mul_le_mul (hC w hw) (coarse χ (ne_one χ hχ) hw) (norm_nonneg _) hc0.le
  refine (slope_bound hd z hz).trans ?_
  rw [show 4*(C*(4*ZeroAbel.K*q)) = 4*C*(4*ZeroAbel.K)*q by ring]
  exact mul_le_mul (le_max_right _ _) (le_self_pow₀ hq (by decide)) (by positivity) (by positivity)

theorem growth_pair (hc : Target χ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℕ, ∀ [NeZero r], ∀ ψ : DirichletCharacter ℂ r, Target ψ → q ≠ r →
      ∀ z ∈ sphere (2:ℂ) (3/2), ‖dslope (doubleL χ ψ) 1 z‖ ≤ C*(r:ℝ)^2 := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (2:ℂ) (3/2)).exists_bound_of_continuousOn
    (good χ hc).entire.continuous.continuousOn
  have h0 : 0 ≤ ZeroAbel.K := tsum_nonneg ZeroAbel.p_nonneg
  have hc0 : 0 ≤ C := (norm_nonneg _).trans (hC 2 (mem_closedBall_self (by norm_num)))
  let B := 4*C*(4*ZeroAbel.K)^2*q
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro r _ ψ hp hn z hz
  have hd : ∀ w : ℂ, ‖w-2‖ ≤ 3/2 → ‖doubleL χ ψ w‖ ≤
      C*((4*ZeroAbel.K*r)*(4*ZeroAbel.K*(↑(q*r:ℕ):ℝ))) := by
    intro w hw
    rw [doubleL,norm_mul,norm_mul]
    exact mul_le_mul (hC w (by rw [mem_closedBall,dist_eq_norm]; exact hw))
      (mul_le_mul (coarse ψ (ne_one ψ hp) hw) (coarse _ (mix_ne χ ψ hc hp hn) hw)
        (norm_nonneg _) (by positivity)) (by positivity) hc0
  refine (slope_bound hd z hz).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg (r:ℝ)))
  rw [Nat.cast_mul]
  unfold B
  exact le_of_eq (by ring)

end

#print axioms Z_one
#print axioms Z_right
#print axioms bound_Z
#print axioms one
#print axioms good
#print axioms good_pair
#print axioms slope_bound
#print axioms growth_single
#print axioms growth_pair
end GoldbachZfcReduction.SiegelProducts
