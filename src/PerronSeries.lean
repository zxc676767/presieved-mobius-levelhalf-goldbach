import PerronWindow

set_option autoImplicit false
namespace GoldbachZfcReduction.PerronSeries
noncomputable section
open Complex intervalIntegral MeasureTheory PerronBox PerronWindow ArithmeticFunction Finset Filter

def coeff (n : ℕ) : ℂ := (moebius n:ℂ)/n
def weight (u : ℝ) (n : ℕ) := (n:ℝ)^(-(1+u))
def integrand (y : ℝ) (z : ℂ) := ker y z * (riemannZeta (1+z))⁻¹
def piece (N M : ℕ) (z : ℂ) := ∑ n ∈ Icc 1 M, coeff n * ker (gap N n) z

theorem coeff_le (n : ℕ) : ‖coeff n‖ ≤ 1/(n:ℝ) := by
  rw [coeff,norm_div,Complex.norm_intCast,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (MertensIdentity.unit n) (Nat.cast_nonneg _)

theorem scale {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (u : ℝ) :
    1/(n:ℝ)*Real.exp (u*gap N n) = Real.exp (u*Real.log N)*weight u n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [weight,neg_add,Real.rpow_add hp,Real.rpow_neg_one,Real.rpow_def_of_pos hp,
    gap,mul_sub,sub_eq_add_neg,Real.exp_add,show Real.log n * -u = -(u*Real.log n) by ring]
  ring

theorem total {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (M : ℕ) :
    (∑ n ∈ Icc 1 M, weight u n) ≤ 16/u := by
  have he : ∀ m : ℕ, ‖ZetaCell.part (1+(u:ℂ)) m‖ = ∑ n ∈ Icc 1 m, weight u n := by
    intro m
    have hr : ZetaCell.part (1+(u:ℂ)) m = ((∑ n ∈ Icc 1 m, weight u n : ℝ):ℂ) := by
      rw [ZetaCell.part,Complex.ofReal_sum]
      exact sum_congr rfl fun n _ => by
        rw [weight,Complex.ofReal_cpow (Nat.cast_nonneg _)]
        push_cast
        rfl
    rw [hr,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => by unfold weight; positivity)]
  refine le_trans ?_ (ZetaStrip.axis hu (by linarith))
  apply ge_of_tendsto (ZetaApprox.series (s:=1+(u:ℂ)) (by simp [hu])).norm
  filter_upwards [eventually_ge_atTop M] with m hm
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hm)
    fun _ _ _ => by unfold weight; positivity

theorem split_term {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (z : ℂ) :
    coeff n * ker (gap N n) z =
    ker (Real.log N) z * LSeries.term (fun k => (moebius k:ℂ)) (1+z) n := by
  have hn' : n ≠ 0 := by omega
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn'
  rw [coeff,PerronBox.ker,gap,PerronBox.ker,LSeries.term,if_neg hn',Complex.cpow_add _ _ hn0,Complex.cpow_one,
    Complex.cpow_def_of_ne_zero hn0,Complex.ofReal_sub,mul_sub,Complex.exp_sub,
    Complex.ofReal_log (Nat.cast_nonneg n),Complex.ofReal_natCast,mul_comm z (Complex.log n)]
  ring

theorem point_limit {u : ℝ} (hu : 0 < u) (N : ℕ) (t : ℝ) :
    Tendsto (fun M => piece N M (pt u t)) atTop (nhds (integrand (Real.log N) (pt u t))) := by
  let z := pt u t
  have hr : 1 < (1+z).re := by simp [z,pt,hu]
  have he := LSeries_one_mul_Lseries_moebius hr
  rw [LSeries_one_eq_riemannZeta hr] at he
  have hs := (LSeriesSummable_moebius_iff.mpr hr).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  unfold integrand
  rw [inv_eq_of_mul_eq_one_right he]
  refine (hs.const_mul (ker (Real.log N) z)).congr' (Eventually.of_forall fun M => ?_)
  change ker (Real.log N) z * (∑ n ∈ range (M+1),
    LSeries.term (fun k => (moebius k:ℂ)) (1+z) n) = piece N M z
  rw [mul_sum,piece]
  symm
  refine (sum_congr rfl fun n hn => split_term (mem_Icc.mp hn).1 N z).trans (sum_subset
    (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)) ?_)
  intro n hn h
  rw [mem_range] at hn
  rw [mem_Icc] at h
  have h0 : n = 0 := by omega
  simp [h0,LSeries.term]

end

#print axioms coeff_le
#print axioms scale
#print axioms total
#print axioms split_term
#print axioms point_limit
end GoldbachZfcReduction.PerronSeries
