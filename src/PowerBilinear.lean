import PowerExchange

set_option autoImplicit false
namespace GoldbachZfcReduction.PowerBilinear
noncomputable section
open Finset Filter Real PowerLengths PowerWindow PowerDensities CollarPower PowerExchange
open Paper7Series Paper7PrimeRows PowerResidual
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime vonMangoldt_le_log)

def term (X p m : ℕ) :=
    vonMangoldt p / log p * (vonMangoldt (X-p*m) - singular X) * vonMangoldt m

def old (X Y p m : ℕ) :=
    if p ∈ active X Y then (vonMangoldt (X-p*m) - singular X * mult p)*vonMangoldt m else 0

def corr (X Y : ℕ) := sumRegion X Y (term X)

variable {X Y p m : ℕ}

theorem represent (X Y : ℕ) : sumRegion X Y (old X Y) = centered X Y := by
  have hs : active X Y ⊆ Ioc Y X := fun p hp =>
    mem_Ioc.mpr ⟨(bounds hp).1, (mem_Ioc.mp (mem_filter.mp hp).1).2.trans
      ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))⟩
  rw [sumRegion,centered,← sum_subset hs (f:=fun p => ∑ m ∈ Ioc Y (stop X p), old X Y p m)
    (fun p _ hp => by simp [old,hp])]
  exact sum_congr rfl fun p hp => sum_congr rfl fun m _ => if_pos hp

theorem loss (h : Good X Y) (hp : p ∈ Ioc Y X) (hm : m ∈ Ioc Y (stop X p))
    (ha : p ∉ active X Y) : vonMangoldt p ≤ removed X p := by
  have hp' : 0 < p := by linarith [(mem_Ioc.mp hp).1]
  have hh : Y+1 ≤ (X-2)/p := (mem_Ioc.mp hm).1.trans_le (mem_Ioc.mp hm).2
  have hf : p ≤ (X-2)/(Y+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by
      rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le hp').mp hh)
  unfold removed
  by_cases hpr : p.Prime
  · have hd : p ∣ X := by
      by_contra hw
      exact ha (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1,hf⟩,hpr,hw⟩)
    rw [if_pos (Nat.mem_primeFactors.mpr ⟨hpr,hd,h.pos.ne'⟩),vonMangoldt_apply_prime hpr]
    exact le_add_of_nonneg_left (ProperMass.nonneg _)
  rw [nonprime hpr]
  exact le_add_of_nonneg_right (by split <;> simp [log_natCast_nonneg])

theorem logged (h : Good X Y) (hp : p ∈ Ioc Y X) : log X / 4 ≤ log p :=
  h.wide.trans (log_le_log (by exact_mod_cast (show 0 < Y by linarith [h.low]))
    (by exact_mod_cast (mem_Ioc.mp hp).1.le))

theorem excluded (h : Good X Y) (hp : p ∈ Ioc Y X) (hm : m ∈ Ioc Y (stop X p))
    (ha : p ∉ active X Y) :
    |term X p m| ≤ 4*singular X * (removed X p * vonMangoldt m) := by
  have hl := h.big
  have hs := Paper7Series.positive X
  have hsn := zero_le_one.trans hs
  have hp' := logged h hp
  have hpl : 0 < log p := by linarith
  have hr : 0 ≤ vonMangoldt p / log p := div_nonneg vonMangoldt_nonneg hpl.le
  have hu : vonMangoldt (X-p*m) ≤ log X :=
    vonMangoldt_le_log.trans (by
      by_cases hn : X-p*m = 0
      · rw [hn,Nat.cast_zero,log_zero];linarith
      exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) (by exact_mod_cast Nat.sub_le X (p*m)))
  have hd : |vonMangoldt (X-p*m) - singular X| ≤ log X * singular X := by
    rw [abs_le]
    constructor <;> nlinarith only [hs,hl,hu,show 0 ≤ vonMangoldt (X-p*m) from vonMangoldt_nonneg]
  rw [term,abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg vonMangoldt_nonneg]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hr) vonMangoldt_nonneg).trans
  have ht := mul_le_mul_of_nonneg_left (show log X ≤ 4*log p by linarith)
    (div_nonneg (show 0 ≤ vonMangoldt p from vonMangoldt_nonneg) hpl.le)
  have he : vonMangoldt p / log p * log X ≤ 4*removed X p := by
    apply ht.trans
    rw [show vonMangoldt p / log p * (4*log p) = 4*vonMangoldt p by field_simp; ring]
    exact mul_le_mul_of_nonneg_left (loss h hp hm ha) (by norm_num)
  rw [← mul_assoc (vonMangoldt p / log p)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hsn)
    (show 0 ≤ vonMangoldt m from vonMangoldt_nonneg)).trans (le_of_eq (by ring))

theorem included (h : Good X Y) (hw : (log X)^4 ≤ (Y:ℝ)) (hp : p ∈ Ioc Y X)
    (hm : m ∈ Ioc Y (stop X p)) (ha : p ∈ active X Y) :
    |term X p m - old X Y p m| ≤ singular X * (vonMangoldt p / (log X)^2) := by
  have hl : 12 ≤ log X := h.big
  have hl' : 0 < log X := by linarith
  have hp' := logged h hp
  have ht : 1 ≤ log p := by linarith
  have hpl : 0 < log p := by linarith
  have hs := zero_le_one.trans (Paper7Series.positive X)
  have hv : (Y:ℝ)+1 ≤ p := by exact_mod_cast (mem_Ioc.mp hp).1
  have hd : 0 < (p:ℝ)-1 := by linarith [h.above]
  have hm0 : 0 < m := by linarith [(mem_Ioc.mp hm).1]
  have hm1 : m ≤ X := (mem_Ioc.mp hm).2.trans
    ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have hu : vonMangoldt m ≤ log X := vonMangoldt_le_log.trans
    (log_le_log (by exact_mod_cast hm0) (by exact_mod_cast hm1))
  have hb : vonMangoldt m / ((p:ℝ)-1) ≤ log p / (log X)^2 := by
    rw [div_le_div_iff₀ hd (by positivity)]
    have h4 : (log X)^3 ≤ (log X)^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith only [h4,hw,hv,mul_le_mul_of_nonneg_right hu (sq_nonneg (log X)),
      le_mul_of_one_le_left hd.le ht]
  rw [old,if_pos ha,term,vonMangoldt_apply_prime (bounds ha).2.1,div_self hpl.ne',one_mul]
  rw [show (vonMangoldt (X-p*m) - singular X)*vonMangoldt m -
      (vonMangoldt (X-p*m) - singular X * mult p)*vonMangoldt m =
      singular X * (vonMangoldt m / ((p:ℝ)-1)) by unfold mult;field_simp;ring]
  rw [abs_of_nonneg (mul_nonneg hs (div_nonneg vonMangoldt_nonneg hd.le))]
  exact mul_le_mul_of_nonneg_left hb hs

theorem baseline (h : Good X Y) :
    sumRegion X Y (fun p _ => vonMangoldt p / (log X)^2) ≤ 2*X/log X := by
  have hl : 0 < log X := by linarith [h.big]
  have ht := div_le_div_of_nonneg_right (PowerExchange.mass h) (sq_nonneg (log X))
  apply le_trans _ (ht.trans (le_of_eq (by field_simp; ring)))
  rw [sumRegion,sum_div]
  refine sum_le_sum fun p _ => ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,← mul_div_assoc,mul_comm ((↑(stop X p - Y)):ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.sub_le (stop X p) Y) vonMangoldt_nonneg) (sq_nonneg _)

theorem difference (h : Good X Y) (hw : (log X)^4 ≤ (Y:ℝ)) :
    |corr X Y - centered X Y| ≤ 74*singular X * X / log X := by
  have hs := zero_le_one.trans (Paper7Series.positive X)
  have he := mul_le_mul_of_nonneg_left (budget h hw) (show 0 ≤ 4*singular X by positivity)
  have ht := mul_le_mul_of_nonneg_left (baseline h) hs
  apply le_trans _ ((add_le_add he ht).trans (le_of_eq (by ring)))
  rw [corr,← represent]
  unfold sumRegion
  rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun p hp => ?_
  rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun m hm => ?_
  by_cases ha : p ∈ active X Y
  · apply (included h hw hp hm ha).trans
    exact le_add_of_nonneg_left (mul_nonneg (by positivity)
      (mul_nonneg (removed_pos X p) vonMangoldt_nonneg))
  · rw [old,if_neg ha,sub_zero]
    apply (excluded h hp hm ha).trans
    exact le_add_of_nonneg_right (mul_nonneg hs (div_nonneg vonMangoldt_nonneg (sq_nonneg _)))

end

#print axioms represent
#print axioms loss
#print axioms logged
#print axioms excluded
#print axioms included
#print axioms baseline
#print axioms difference
end GoldbachZfcReduction.PowerBilinear
