import ConductorExact

set_option autoImplicit false
namespace GoldbachZfcReduction.ConductorBias
noncomputable section
open Finset DirichletCharacter BVCharacter BVConductor ProgressionBridge
open scoped Classical

def bias (X t r : ℕ) : ℝ :=
  ∑ χ ∈ primitive r, (χ (X:ZMod r)⁻¹ * twist χ t).re
def low (X t R q : ℕ) : ℝ :=
  (∑ r ∈ Icc 1 R, if r ∣ q then bias X t r else 0) * LevelHalf.localFactor X q
def high (X R r : ℕ) : ℝ := if R < r then mass X r else 0
def excess (X R q : ℕ) : ℝ :=
  (∑ r ∈ q.divisors, high X R r) / q.totient + 3*(Real.log X)^2

theorem high_pos (X R r : ℕ) : 0 ≤ high X R r := ite_nonneg (positive _ _) le_rfl

theorem excess_pos (X R q : ℕ) : 0 ≤ excess X R q :=
  add_nonneg (div_nonneg (sum_nonneg fun _ _ => high_pos ..) (Nat.cast_nonneg _)) (by positivity)

theorem bias_bound {X t r : ℕ} (hr : 0 < r) (ht : t ≤ X) :
    |bias X t r| ≤ r * ((X:ℝ)*Real.log X) := by
  have hl := Real.log_natCast_nonneg X
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((X:ℝ)*Real.log X) ?_).trans ?_)
  · intro χ _
    refine (Complex.abs_re_le_abs _).trans ?_
    change ‖χ (X:ZMod r)⁻¹ * twist χ t‖ ≤ _
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
    exact le_trans (le_sup' (fun n => ‖twist χ n‖) (mem_range.mpr (Nat.lt_succ_of_le ht)))
      (VaughanTypeI.raw_bound X χ)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (VaughanTypeI.primitive_count hr).trans (Nat.totient_le r)) (by positivity)

theorem inverse_eval {q r X : ℕ} (hd : r ∣ q) (hc : Nat.Coprime q X)
    (χ : DirichletCharacter ℂ r) :
    changeLevel hd χ (X:ZMod q)⁻¹ = χ (X:ZMod r)⁻¹ := by
  have hu := (ZMod.isUnit_iff_coprime X q).mpr hc.symm
  have he : ZMod.cast ((↑hu.unit⁻¹:ZMod q)) = ((X:ZMod r)⁻¹) := by
    change (ZMod.unitsMap hd (hu.unit⁻¹) : ZMod r) = _
    rw [map_inv,← ZMod.inv_coe_unit,ConductorExact.unit_cast hd _ X hu.unit_spec]
  rw [← hu.unit_spec,ZMod.inv_coe_unit,changeLevel_eq_cast_of_dvd,he]

theorem transfer {q X t : ℕ} (hl : 1 ≤ Real.log X) (ht : t ≤ X)
    (hq : 0 < q) (hqx : q ≤ X) (hc : Nat.Coprime q X) :
    |q.totient * prefixSum X q t - ∑ r ∈ q.divisors, bias X t r| ≤
      (q.totient:ℝ) * (3*(Real.log X)^2) := by
  letI : NeZero q := ⟨hq.ne'⟩
  let f := fun χ : DirichletCharacter ℂ q => (χ (X:ZMod q)⁻¹ * twist χ t).re
  have he : (∑ χ, f χ) = (q.totient:ℝ) * prefixSum X q t := by
    have h := congrArg Complex.re (transform hq hc t)
    simpa only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.ofReal_re,
      Complex.natCast_im,zero_mul,sub_zero] using h
  have hn := ConductorExact.reindex (q:=q) (fun _ => 3*(Real.log X)^2)
  rw [sum_const,card_univ,size hq,nsmul_eq_mul] at hn
  rw [← he,ConductorExact.reindex (q:=q) f,hn]
  simp only [bias,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun χ _ => ?_)
  have hd := (Nat.mem_divisors.mp hr).1
  have h := BVInduction.difference (hq.trans_le hqx) ht hq hd χ
  simp only [err,changeLevel_eq_one_iff,sub_sub_sub_cancel_right] at h
  unfold f back
  simp only [dif_pos hd,inverse_eval hd hc,← Complex.sub_re,← mul_sub]
  refine (Complex.abs_re_le_abs _).trans ?_
  change ‖χ (X:ZMod r)⁻¹ * (twist (changeLevel hd χ) t - twist χ t)‖ ≤ _
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (h.trans ?_)
  have hh := BVArithmetic.count hl hq hqx
  nlinarith [mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ Real.log X)]

theorem low_divisors (X t R : ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ r ∈ Icc 1 R, if r ∣ q then bias X t r else 0) =
      ∑ r ∈ q.divisors, if r ≤ R then bias X t r else 0 := by
  rw [← sum_filter,← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext r
  simp only [mem_filter,mem_Icc,Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨h.2,hq.ne'⟩,h.1.2⟩,fun h =>
    ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hq,h.2⟩,h.1.1⟩⟩

theorem estimate {q X t R : ℕ} (hl : 1 ≤ Real.log X) (ht : t ≤ X) (hr : 1 ≤ R)
    (hq : 0 < q) (hqx : q ≤ X) (hc : Nat.Coprime q X) :
    |prefixSum X q t - low X t R q| ≤ excess X R q := by
  have hh : |(∑ r ∈ q.divisors, bias X t r) -
      ∑ r ∈ q.divisors, if r ≤ R then bias X t r else 0| ≤
      ∑ r ∈ q.divisors, high X R r := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r h => ?_)
    by_cases hs : r ≤ R
    · rw [if_pos hs,sub_self,abs_zero]; exact high_pos ..
    rw [if_neg hs,sub_zero,high,if_pos (by omega),bias,mass]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun χ hχ => ?_)
    have hp : χ.conductor = r := (mem_filter.mp hχ).2
    have hn : χ ≠ 1 := by
      intro he
      rw [he,conductor_one (Nat.pos_of_mem_divisors h).ne'] at hp
      omega
    have hb := bounded ht χ
    rw [err,if_neg hn,sub_zero] at hb
    refine (Complex.abs_re_le_abs _).trans ?_
    change ‖χ (X:ZMod r)⁻¹ * twist χ t‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans hb
  have hp : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,low,LevelHalf.localFactor,
    if_pos hc,low_divisors X t R hq,← div_eq_mul_inv,mul_div_cancel₀ _ hp.ne',excess,
    mul_add,mul_div_cancel₀ _ hp.ne',add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add (transfer hl ht hq hqx hc) hh)

end

#print axioms high_pos
#print axioms excess_pos
#print axioms bias_bound
#print axioms inverse_eval
#print axioms transfer
#print axioms low_divisors
#print axioms estimate
end GoldbachZfcReduction.ConductorBias
