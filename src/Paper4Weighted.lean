import Paper4Budget
import SieveGauss

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Weighted
noncomputable section
open Finset Real MeasureTheory PairDeletion ReflectionWave WaveEnergy
open Paper4Cross Paper4Budget Paper4Difference
open ArithmeticFunction (moebius vonMangoldt)
open scoped ComplexConjugate
variable {q N Q : ℕ} [NeZero q] {f η : ℝ → ℝ} {A F B C J : ℝ}

def prime (N : ℕ) (f : ℝ → ℝ) := wave (2*N) (fun n => vonMangoldt n * sample N f n)
def factor (q : ℕ) [NeZero q] (X : ℕ) :=
  ∑ a : (ZMod q)ˣ, ((moebius q:ℂ) / q.totient)^2 *
    conj (phase (X * SieveFarey.coord ⟨q,a⟩))

def shifted (q N : ℕ) [NeZero q] (f : ℝ → ℝ) (t : ℝ) :=
  ∑ a : (ZMod q)ˣ, (prime N f (SieveFarey.coord ⟨q,a⟩+t))^2 *
    conj (phase (((2*N:ℕ):ℝ)*(SieveFarey.coord ⟨q,a⟩+t)))

theorem coordinates (a : (ZMod q)ˣ) (f : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    prime N f (SieveFarey.coord ⟨q,a⟩+t) =
      Paper4MainError.full (domain (2*N)) (coeff N f t) (a:ZMod q) := by
  unfold prime wave Paper4MainError.full
  refine sum_congr rfl fun n _ => ?_
  rw [coeff,mul_add,← ReflectionWave.add,SieveGauss.exponential,mul_comm (a:ZMod q)]
  ring

theorem pointwise (q : ℕ) [NeZero q] (N : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    ‖shifted q N f t - factor q (2*N) * Paper4Period.main (2*N) (sample N f) t‖ ≤
      cost q N f t := by
  unfold shifted factor cost
  rw [sum_mul,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  let S := prime N f (SieveFarey.coord ⟨q,a⟩+t)
  let P := model q (mainWave N f t)
  let u := conj (phase (((2*N:ℕ):ℝ)*(SieveFarey.coord ⟨q,a⟩+t)))
  have hu : ‖u‖ = 1 := by unfold u; rw [RCLike.norm_conj,modulus]
  have he : ((moebius q:ℂ) / q.totient)^2 * conj (phase (((2*N:ℕ):ℝ)*
      SieveFarey.coord ⟨q,a⟩)) * Paper4Period.main (2*N) (sample N f) t = P^2*u := by
    unfold u P model mainWave Paper4Period.main
    rw [mul_add,← ReflectionWave.add,map_mul]
    ring
  rw [he,← sub_mul,norm_mul,hu,mul_one,← coordinates]
  exact difference S P

theorem factor_bound (q : ℕ) [NeZero q] (X : ℕ) :
    ‖factor q X‖ ≤ (q.totient:ℝ)⁻¹ := by
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((1/(q.totient:ℝ))^2) ?_).trans ?_)
  · intro a _
    rw [norm_mul,RCLike.norm_conj,modulus,mul_one,norm_pow,norm_div,
      Complex.norm_natCast,← Paper4Principal.principal]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (Paper4Principal.principal_bound q) hp.le) _
  · rw [card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    exact le_of_eq (by field_simp; ring)


theorem width_le (hn : 16 ≤ N) (hl : 2 ≤ log N)
    (hq : (q:ℝ) ≤ √(2*(N:ℝ))/(log N)^A) : width N A ≤ radius N q := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hl0 : 0 < log N := by linarith
  have he := (le_div_iff₀ (by positivity)).mp hq
  have hu := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ √(2*(N:ℝ)))
  rw [← sq,Real.sq_sqrt (by positivity)] at hu
  rw [width,radius,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

def piece (q N : ℕ) [NeZero q] (A : ℝ) (f η : ℝ → ℝ) :=
  ∫ t in -width N A..width N A, (η (t/width N A):ℂ) * shifted q N f t

theorem replace_one (hn : 16 ≤ N) (hl : 2 ≤ log N)
    (hq : (q:ℝ) ≤ √(2*(N:ℝ))/(log N)^A)
    (hc : Continuous η) (he : ∀ x, |η x| ≤ J) (f : ℝ → ℝ) :
    ‖piece q N A f η - factor q (2*N)*localized N A f η‖ ≤
      J * (∫ t in -radius N q..radius N q, cost q N f t) := by
  have hu := width_le hn hl hq
  have hj := (abs_nonneg _).trans (he 0)
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hl0 : 0 < log N := by linarith
  have hw : 0 ≤ width N A := by unfold width; positivity
  have hc' : Continuous (fun t => (η (t/width N A):ℂ)) :=
    Complex.continuous_ofReal.comp (hc.comp (continuous_id.div_const _))
  have hs : Continuous (shifted q N f) := by
    refine continuous_finset_sum _ fun a _ => ?_
    have ht : Continuous (fun t => SieveFarey.coord ⟨q,a⟩+t) :=
      continuous_const.add continuous_id
    exact (((continuous_wave _ _).comp ht).pow 2).mul ((continuous_phase _).comp ht).star
  have hm := hc'.mul (Paper4Period.cont (2*N) (sample N f))
  have hf := (continuous_const (y:=factor q (2*N))).mul hm
  have hd := (hc'.mul hs).sub hf
  have hb := cost_cont q N f
  rw [piece,localized,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    ((hc'.mul hs).intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_integral_norm (neg_le_self hw)).trans ?_
  refine (intervalIntegral.integral_mono_on (neg_le_self hw)
    (hd.norm.intervalIntegrable _ _) ((continuous_const.mul hb).intervalIntegrable _ _)
    (g:=fun t => J*cost q N f t) ?_).trans ?_
  · intro t _
    rw [mul_left_comm (factor q (2*N)),← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (he _) (pointwise q N f t) (norm_nonneg _) hj
  · rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
      (neg_le_neg hu) (neg_le_self hw) hu (Filter.Eventually.of_forall ?_)
      (hb.intervalIntegrable _ _)) hj
    intro t
    unfold cost price
    exact sum_nonneg fun _ _ => by positivity


def arcs (N Q : ℕ) (A : ℝ) (f η : ℝ → ℝ) := ∑ i ∈ range Q, piece (i+1) N A f η
def series (X Q : ℕ) := ∑ i ∈ range Q, factor (i+1) X

theorem replace_all (hn : 16 ≤ N) (hl : 2 ≤ log N) (ha : 6 ≤ A)
    (hq : (Q:ℝ) ≤ √(2*(N:ℝ))/(log N)^A) (hc : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ F) (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hd : ContDiff ℝ 4 f) (hb : ∀ x, ‖iteratedDeriv 4 f x‖ ≤ B)
    (hη : Continuous η) (he : ∀ x, |η x| ≤ J)
    (hm : ∀ q, 1 ≤ q → q ≤ Q →
      mean q N f C (log N/N) ∧ mean q N f C (radius N q)) :
    ‖arcs N Q A f η - series (2*N) Q * localized N A f η‖ ≤
      J*((6*(8*F^2+B^2)+32*(C+36*F^2))*N/(log N)^2) := by
  rw [arcs,series,sum_mul,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (aggregate hn hl ha hq hc hf hs hd hb hm) ((abs_nonneg _).trans (he 0))))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : i+1 ≤ Q := mem_range.mp hi
  exact replace_one hn hl ((show (((i+1:ℕ):ℝ)) ≤ Q by exact_mod_cast hi').trans hq) hη he f

theorem series_bound (hn : 16 ≤ N) (hl : 2 ≤ log N) (ha : 6 ≤ A)
    (hq : (Q:ℝ) ≤ √(2*(N:ℝ))/(log N)^A) :
    ‖series (2*N) Q‖ ≤ 6*(log N)^2 := by
  have hh : Q ≤ N := by
    by_cases h : Q = 0
    · omega
    · exact (geometry hn hl (Nat.pos_of_ne_zero h) (scale hl ha hq le_rfl)).1
  have ht := BVArithmetic.totient_sum (by linarith : 1 ≤ log N) hh
  rw [← Nat.Ico_succ_right,sum_Ico_eq_sum_range,Nat.succ_sub_one] at ht
  simp only [add_comm 1] at ht
  exact (norm_sum_le _ _).trans ((sum_le_sum fun _ _ => factor_bound _ _).trans ht)

open Filter

/-- Explicitly weighted, shifted arcs and the actual truncated singular series.
    The remaining analytic hypothesis concerns only two widths per character. -/
theorem truncated (hd : ContDiff ℝ 4 f) (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hη : Continuous η) (hz : ∀ x, |x| ≤ 1/2 → η x = 1) (he : ∀ x, 1 ≤ |x| → η x = 0)
    (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 6 ≤ A → ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ,
      (Q:ℝ) ≤ √(2*(N:ℝ))/(log N)^A →
      (∀ q, 1 ≤ q → q ≤ Q → mean q N f C (log N/N) ∧ mean q N f C (radius N q)) →
      ‖arcs N Q A f η - series (2*N) Q * ((N:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤
        K * (N:ℝ)/(log N)^2 := by
  obtain ⟨K,hk,hmain⟩ := double_main hd hs hη hz he
  obtain ⟨J,hj,hJ⟩ := eta_bound hη he
  have hF := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  obtain ⟨F,hf⟩ := hF.exists_bound_of_continuous hd.continuous
  obtain ⟨B,hb⟩ := (Paper4Difference.compact hF 4).exists_bound_of_continuous
    (hd.continuous_iteratedDeriv 4 (by norm_num))
  have hu : ∀ x, |η x| ≤ J+1 := by
    intro x
    have hh := (abs_sub_abs_le_abs_sub (η x) 1).trans (hJ x)
    rw [abs_one] at hh
    linarith
  let U := 6*(8*F^2+B^2)+32*(C+36*F^2)
  refine ⟨(J+1)*U + 6*K,by unfold U; positivity,?_⟩
  intro A ha
  have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 2)
  filter_upwards [hmain A,ht,eventually_ge_atTop 16] with N hm hl hn
  change 2 ≤ log N at hl
  intro Q hq hc'
  have h0 : 0 < log N := by linarith
  have hl4 : (log N)^4 ≤ (log N)^(7*A) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have hd' := hm.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hl4) hk.le)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (series (2*N) Q * localized N A f η) _).trans ?_
  rw [← mul_sub,norm_mul]
  refine (add_le_add (replace_all hn hl ha hq hc hf hs hd hb hη hu hc')
    (mul_le_mul (series_bound hn hl ha hq) hd' (norm_nonneg _) (by positivity))).trans ?_
  unfold U
  exact le_of_eq (by field_simp; ring)

end

#print axioms coordinates
#print axioms pointwise
#print axioms factor_bound
#print axioms width_le
#print axioms replace_one
#print axioms replace_all
#print axioms series_bound
#print axioms truncated
end GoldbachZfcReduction.Paper4Weighted
