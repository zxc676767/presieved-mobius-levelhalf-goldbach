import ProductRows

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductLift
noncomputable section
open Finset Real Paper7PrimeRows PowerLengths ProductRows WeightedPan DirichletCharacter
open scoped Classical

def fee (X Y Q r : ℕ) : ℝ :=
  if r ≤ Q/Y then 6 * dual X Y * (log X)^2 else 0

variable {X Y Q q r p : ℕ}

theorem unit_change (hd : r ∣ q) (χ : DirichletCharacter ℂ r)
    (hp : p.Prime) (h : ¬ p ∣ q ∨ p ∣ r) :
    changeLevel hd χ p = χ p := by
  rcases h with h|h
  · have hu := (ZMod.isUnit_iff_coprime p q).mpr (hp.coprime_iff_not_dvd.mpr h)
    rw [← hu.unit_spec,changeLevel_eq_cast_of_dvd,hu.unit_spec,ZMod.cast_natCast hd]
  · have hn (t : ℕ) (ht : p ∣ t) : ¬ IsUnit (p:ZMod t) :=
      fun hu => hp.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime p t).mp hu) ht
    rw [MulChar.map_nonunit _ (hn q (h.trans hd)),MulChar.map_nonunit _ (hn r h)]

theorem exact_change (hq : 0 < q) (hu : q ≤ Q) (hd : r ∣ q) (χ : DirichletCharacter ℂ r)
    (hy : 0 < Y) (hr : Q/Y < r) (hp : p ∈ active X Y) : changeLevel hd χ p = χ p := by
  have hpr := (bounds hp).2.1
  apply unit_change hd χ hpr
  by_cases h : p ∣ q
  · right
    obtain ⟨k,hk⟩ := hd
    rw [hk] at h hq hu
    exact (hpr.dvd_mul.mp h).resolve_right fun hh => by
      have hky := (bounds hp).1.le.trans (Nat.le_of_dvd (show 0 < k by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hq) hh)
      exact (not_le_of_gt hr) ((Nat.le_div_iff_mul_le (by omega : 0 < Y)).mpr
        ((Nat.mul_le_mul_left r hky).trans hu))
  exact Or.inl h

def cost (X q p : ℕ) := if p ∣ q then log X else 0

theorem cost_total (hq : 0 < q) (hu : q ≤ X) (hl : 1 ≤ log X) (Y : ℕ) :
    ∑ p ∈ active X Y, cost X q p ≤ 3*(log X)^2 := by
  have hs : (active X Y).filter (fun p => p ∣ q) ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(bounds hp).2.1,hd,hq.ne'⟩
  rw [show cost X q = fun p => if p ∣ q then log X else 0 from rfl,← sum_filter,sum_const,nsmul_eq_mul]
  have hc : (((active X Y).filter (fun p => p ∣ q)).card:ℝ) ≤ q.primeFactors.card := by exact_mod_cast card_le_card hs
  exact (mul_le_mul_of_nonneg_right (hc.trans (show (q.primeFactors.card:ℝ) ≤ 3*log X by linarith [BVArithmetic.count hl hq hu]))
    (log_natCast_nonneg X)).trans (le_of_eq (by ring))

theorem difference (hq : 0 < q) (hu : q ≤ Q) (hv : Q ≤ X) (hl : 1 ≤ log X)
    (hy : 0 < Y) (hd : r ∣ q) (χ : DirichletCharacter ℂ r) :
    ‖drift X Y (changeLevel hd χ) - drift X Y χ‖ ≤ fee X Y Q r := by
  letI : NeZero q := ⟨hq.ne'⟩
  simp only [drift,changeLevel_eq_one_iff,sub_sub_sub_cancel_right,raw,VaughanBilinear.block,
    one_mul,← sum_sub_distrib]
  rw [fee]
  split
  case isFalse h =>
    apply le_of_eq
    rw [norm_eq_zero]
    exact sum_eq_zero fun p hp => sum_eq_zero fun m hm => by
      rw [exact_change hq hu hd χ hy (lt_of_not_ge h) hp,exact_change hq hu hd χ hy (lt_of_not_ge h) hm,sub_self]
  have hn (p : ℕ) : 0 ≤ cost X q p := by unfold cost; split <;> simp [log_natCast_nonneg]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ p ∈ active X Y, ∑ m ∈ active X Y, (cost X q p + cost X q m))
  · refine sum_le_sum fun p hp => (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
    split
    · have hb : ‖χ p * ((log m:ℂ) * χ m)‖ ≤ log X := by
        rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (log_natCast_nonneg _)]
        exact (mul_le_of_le_one_left (mul_nonneg (log_natCast_nonneg _) (norm_nonneg _)) (χ.norm_le_one _)).trans
          ((mul_le_of_le_one_right (log_natCast_nonneg _) (χ.norm_le_one _)).trans
            (log_le_log (by exact_mod_cast (extent hm).1) (by exact_mod_cast (extent hm).2.1)))
      have hz (a : ℕ) (ha : a ∈ active X Y) (hh : a ∣ q) : changeLevel hd χ a = 0 :=
        MulChar.map_nonunit _ (fun hh' => (bounds ha).2.1.coprime_iff_not_dvd.mp
          ((ZMod.isUnit_iff_coprime a q).mp hh') hh)
      by_cases h : p ∣ q
      · rw [hz _ hp h,zero_mul,zero_sub,norm_neg]
        exact hb.trans (by rw [show cost X q p = log X from if_pos h]; exact le_add_of_nonneg_right (hn m))
      by_cases h' : m ∣ q
      · rw [hz _ hm h',mul_zero,mul_zero,zero_sub,norm_neg]
        exact hb.trans (by rw [show cost X q m = log X from if_pos h']; exact le_add_of_nonneg_left (hn p))
      rw [unit_change hd χ (bounds hp).2.1 (Or.inl h),unit_change hd χ (bounds hm).2.1 (Or.inl h'),sub_self,norm_zero]
      exact add_nonneg (hn _) (hn _)
    rw [sub_self,norm_zero]
    exact add_nonneg (hn _) (hn _)
  have ht : ((active X Y).card:ℝ) ≤ dual X Y := by
    exact_mod_cast (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Ioc]; omega : (Ioc Y (dual X Y)).card ≤ dual X Y)
  have hc := mul_le_mul ht (cost_total hq (hu.trans hv) hl Y) (sum_nonneg fun p _ => hn p) (by positivity)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  linarith only [hc]

end

#print axioms unit_change
#print axioms exact_change
#print axioms cost_total
#print axioms difference
end GoldbachZfcReduction.ProductLift
