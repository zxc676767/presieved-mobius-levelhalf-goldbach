import Paper7Siegel
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Analytic.IteratedFDeriv

set_option autoImplicit false
namespace GoldbachZfcReduction.SiegelTaylor
noncomputable section
open Complex Finset Filter Metric
open scoped NNReal

def coeff (f : ℂ → ℂ) (n : ℕ) :=
  (n.factorial:ℂ)⁻¹ * ((-1:ℂ)^n * iteratedDeriv n f 2)

def pole (a : ℂ) (z : ℂ) := a * (z-1)⁻¹

def half := {s : ℂ | 1 < s.re}

theorem op : IsOpen half := continuous_re.isOpen_preimage _ isOpen_Ioi
theorem two : (2:ℂ) ∈ half := by change 1 < (2:ℂ).re; norm_num

theorem at_two (f : ℂ → ℂ) (n : ℕ) :
    iteratedDerivWithin n f half 2 = iteratedDeriv n f 2 := by
  rw [iteratedDerivWithin,iteratedDeriv_eq_iteratedFDeriv,iteratedFDerivWithin_of_isOpen n op two]

theorem inv_diff : DifferentiableOn ℂ (fun z => (z-1)⁻¹) half := by
  intro z hz
  have he : z-1 ≠ 0 := by
    change 1 < z.re at hz
    intro h
    rw [sub_eq_zero.mp h,one_re] at hz
    exact lt_irrefl _ hz
  exact ((show DifferentiableAt ℂ (fun w : ℂ => w-1) z by fun_prop).inv he).differentiableWithinAt

theorem inv_coef (n : ℕ) : iteratedDeriv n (fun z : ℂ => (z-1)⁻¹) 2 =
    (-1:ℂ)^n * n.factorial := by
  simp only [sub_eq_add_neg]
  rw [iteratedDeriv_comp_add_const n Inv.inv (-1),iteratedDeriv_eq_iterate,iter_deriv_inv']
  dsimp only
  rw [show (2:ℂ)+ -1 = 1 by norm_num,one_zpow,mul_one]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    ring

theorem add_pole {f F : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ)
    (he : half.EqOn F (f + pole a)) (n : ℕ) :
    coeff F n = coeff f n + a := by
  have hp : DifferentiableOn ℂ (pole a) half := inv_diff.const_mul a
  have h1 := iteratedDerivWithin_add two op.uniqueDiffOn
    (hf.differentiableOn.contDiffOn (n:=n) op) (hp.contDiffOn op)
  have h2 := iteratedDerivWithin_const_mul two op.uniqueDiffOn a (inv_diff.contDiffOn (n:=n) op)
  simp only [at_two] at h1 h2
  change iteratedDeriv n (pole a) 2 = _ at h2
  rw [inv_coef] at h2
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [coeff,he.iteratedDeriv_of_isOpen op n two,h1,h2,coeff,mul_add,mul_add]
  congr 1
  rw [show (-1:ℂ)^n*(a*((-1)^n*n.factorial)) = (-1)^n*a*(-1)^n*n.factorial by ring,
    show (-1:ℂ)^n*a*(-1)^n = a by
    rw [mul_right_comm,← pow_add,Even.neg_one_pow ⟨n,rfl⟩,one_mul]]
  field_simp

theorem cauchy {f : ℂ → ℂ} {M : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ z ∈ sphere (2:ℂ) (3/2), ‖f z‖ ≤ M) (n : ℕ) :
    ‖coeff f n‖ ≤ M*(2/3)^n := by
  let R : ℝ≥0 := 3/2
  have hr : 0 < R := by unfold R; norm_num
  have hd := (hf.differentiableOn (s:=closedBall (2:ℂ) R)).hasFPowerSeriesOnBall hr
  have he := hd.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin n => (1:ℂ))
  rw [← iteratedDeriv_eq_iteratedFDeriv] at he
  simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    show (R:ℝ) = 3/2 by norm_num [R]] at he
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [coeff,he,mul_left_comm,inv_mul_cancel_left₀ hn,norm_mul,norm_pow,norm_neg,norm_one,
    one_pow,one_mul,cauchyPowerSeries_apply]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (by norm_num : (0:ℝ) ≤ 3/2) (C:=(2/3)^n * (2/3*M)) ?_).trans_eq (by ring)
  intro z hz
  rw [mem_sphere,dist_eq_norm] at hz
  rw [norm_smul,norm_pow,norm_div,norm_one,norm_smul,norm_inv,hz,
    show (1:ℝ)/(3/2) = 2/3 by norm_num,show ((3:ℝ)/2)⁻¹ = 2/3 by norm_num]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hb z (by rw [mem_sphere,dist_eq_norm]; exact hz)) (by norm_num)) (by positivity)

theorem expansion {f : ℂ → ℂ} (hf : Differentiable ℂ f) (x : ℝ) :
    HasSum (fun n => (coeff f n).re * x^n) (f (2-x)).re := by
  have h : HasSum (fun n => coeff f n * (x:ℂ)^n) (f (2-x)) := by
    convert hasSum_taylorSeries_of_entire hf 2 (2-x) using 1
    funext n
    rw [coeff,smul_eq_mul,smul_eq_mul,show (2:ℂ)-x-2 = -1*x by ring,mul_pow]
    ring
  simpa only [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] using Complex.hasSum_re h

end

#print axioms op
#print axioms two
#print axioms at_two
#print axioms inv_diff
#print axioms inv_coef
#print axioms add_pole
#print axioms cauchy
#print axioms expansion
end GoldbachZfcReduction.SiegelTaylor

set_option autoImplicit false
namespace GoldbachZfcReduction.SiegelGrowth
noncomputable section
open Complex Filter Metric SiegelTaylor

variable {k n : ℕ} {d D M v a : ℝ}

theorem interpolate (hd : 0 < d) (hD : 0 < D) (_ha : 0 ≤ a)
    (hw : (1+2*d)^(k+1) ≤ 3/2) (hsmall : a^k*M ≤ D^(k+1))
    (h1 : v ≤ a) (h2 : v ≤ M*(2/3)^n) :
    v * (1+d)^n ≤ D * ((1+d)/(1+2*d))^n := by
  rcases le_or_gt v 0 with hv|hv
  · exact (mul_nonpos_of_nonpos_of_nonneg hv (by positivity)).trans (by positivity)
  have he : v*(1+2*d)^n ≤ D := by
    apply (pow_le_pow_iff_left₀ (by positivity) hD.le (Nat.succ_ne_zero k)).mp
    rw [mul_pow,← pow_mul, mul_comm n (k+1),pow_mul,pow_succ v]
    have h : v*(1+2*d)^((k+1)*n) ≤ M := by
      rw [pow_mul]
      have hm : 0 ≤ M := nonneg_of_mul_nonneg_left (hv.le.trans h2) (by positivity)
      exact (mul_le_mul h2 (pow_le_pow_left₀ (by positivity) hw n) (by positivity)
        (by positivity)).trans_eq (by rw [mul_assoc,← mul_pow]; norm_num)
    rw [mul_assoc]
    rw [← pow_mul]
    exact (mul_le_mul (pow_le_pow_left₀ hv.le h1 k) h (by positivity) (by positivity)).trans hsmall
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem positive {f F : ℂ → ℂ} {a : ℂ} (hf : Differentiable ℂ f)
    (hb : ∀ z ∈ sphere (2:ℂ) (3/2), ‖f z‖ ≤ M)
    (he : half.EqOn F (f + pole a)) (hpos : ∀ n, 0 ≤ (coeff F n).re)
    (h0 : 1 ≤ (F 2).re) (hM : 1 ≤ M) (hd : 0 < d) (hD : 0 < D)
    (hD1 : D ≤ 1/4) (hD2 : D ≤ d/4) (hD3 : D ≤ (1-(1+d)/(1+2*d))/4)
    (hw : (1+2*d)^(k+1) ≤ 3/2) (hk : k ≠ 0)
    (hsmall : ‖a‖^k*M ≤ D^(k+1)) :
    ‖a‖/d < (f (2-((1+d:ℝ):ℂ))).re := by
  have ha : ‖a‖ ≤ D := by
    apply (pow_le_pow_iff_left₀ (by positivity) hD.le hk).mp
    exact (le_mul_of_one_le_right (by positivity) hM).trans (hsmall.trans
      (by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by linarith)))
  have h2 : 3/4 ≤ (coeff f 0).re := by
    rw [he two,Pi.add_apply,pole,show (2:ℂ)-1 = 1 by norm_num,inv_one,mul_one,Complex.add_re] at h0
    simp only [coeff,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_mul,iteratedDeriv_zero]
    linarith [show a.re ≤ ‖a‖ from re_le_abs a]
  let r := (1+d)/(1+2*d)
  have hr : r < 1 := by unfold r; rw [div_lt_one (by positivity)]; linarith
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hl (n : ℕ) : -(coeff f n).re * (1+d)^n ≤ D*r^n := by
    have hc := hpos n
    rw [add_pole hf a he,Complex.add_re] at hc
    exact interpolate hd hD (norm_nonneg a) hw hsmall
      (by linarith [show a.re ≤ ‖a‖ from re_le_abs a]) ((neg_le_abs _).trans
        ((abs_re_le_abs _).trans (cauchy hf hb n)))
  have hu := (expansion hf (1+d)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hv := ((hasSum_geometric_of_lt_one hr0 hr).mul_left D).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have hb' : 3/4 ≤ (f (2-((1+d:ℝ):ℂ))).re + D*(1-r)⁻¹ := by
    apply ge_of_tendsto (hu.add hv)
    refine Eventually.of_forall fun m => ?_
    simp only [Function.comp_apply]
    rw [← Finset.sum_add_distrib,Finset.sum_range_succ']
    simp only [pow_zero,mul_one]
    have hh : 0 ≤ ∑ i ∈ Finset.range m, ((coeff f (i+1)).re*(1+d)^(i+1)+D*r^(i+1)) :=
      Finset.sum_nonneg fun i _ => by linarith only [hl (i+1)]
    linarith only [hh,h2,hD]
  have hh : D*(1-r)⁻¹ ≤ 1/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < 1-r)]
    change D ≤ (1-r)/4 at hD3
    linarith
  have hh' : ‖a‖/d ≤ 1/4 := by rw [div_le_iff₀ hd]; linarith
  linarith only [hh',hh,hb']

end

#print axioms interpolate
#print axioms positive
end GoldbachZfcReduction.SiegelGrowth
