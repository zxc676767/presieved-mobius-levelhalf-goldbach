import ProductRows

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductLow
noncomputable section
open Filter Finset Real Paper7PrimeRows PowerLengths ProductRows WeightedPan RoughTail
open RoughPrimeSum Paper7Cut LevelHalf
open RoughShort (baseline)
open RoughLength (length)
open ArithmeticFunction (moebius_eq_zero_of_not_squarefree vonMangoldt)
open scoped Classical

def total (X Y : ℕ) := ∑ p ∈ active X Y, ∑ m ∈ ProductRows.slice X Y p, vonMangoldt (X-p*m)*log m
def initial (X Y D : ℕ) := ∑ d ∈ Icc 2 D, weight d * batch X Y d
def tail (X Y D : ℕ) := pure X Y (fun _ => D)

variable {X Y d D : ℕ}

theorem identity (X Y D : ℕ) : initial X Y D + tail X Y D = total X Y := by
  have he : initial X Y D =
      ∑ p ∈ active X Y, ∑ m ∈ ProductRows.slice X Y p, low (X-p*m) D * log m := by
    simp only [initial,batch,low,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun m _ => sum_congr rfl fun d _ => ?_
    split <;> simp
  rw [he,tail,RoughPrimeSum.pure,total,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [RoughThin.primes,ProductRows.slice,← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have ht := PowerLift.extent hp (mem_filter.mp hm).1
  rw [← add_mul,RoughTail.split (by omega : 0 < X-p*m) D]

theorem bad (hc : ¬ Nat.Coprime d X) (Y : ℕ) : batch X Y d = 0 := by
  refine sum_eq_zero fun p hp => sum_eq_zero fun m hm => if_neg fun hd => ?_
  obtain ⟨hh,hg⟩ := mem_filter.mp hm
  have hv : Nat.Coprime X (p*m) := Nat.coprime_mul_iff_right.mpr
    ⟨((bounds hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2).symm,
      (hg.1.coprime_iff_not_dvd.mpr hg.2).symm⟩
  have hn := (PowerLift.extent hp hh).1.trans (Nat.sub_le X 2)
  exact hc (((Nat.coprime_self_sub_right hn).mpr hv).of_dvd_right hd).symm

theorem estimate (hu : D ≤ X) (Y : ℕ) :
    |initial X Y D - length X Y * baseline X D| ≤
    log X * ∑ d ∈ (Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d X),
      |batch X Y d - length X Y * (d.totient:ℝ)⁻¹| := by
  have he : initial X Y D - length X Y * baseline X D =
      ∑ d ∈ (Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d X),
        weight d * (batch X Y d - length X Y * (d.totient:ℝ)⁻¹) := by
    rw [initial,baseline,mul_sum,← sum_sub_distrib,sum_filter]
    symm
    apply Eq.trans (b:=∑ d ∈ Icc 1 D, (weight d * batch X Y d -
      length X Y * (weight d * localFactor X d)))
    · refine sum_congr rfl fun d _ => ?_
      by_cases h : Squarefree d
      · by_cases hc : Nat.Coprime d X
        · rw [if_pos ⟨h,hc⟩,localFactor,if_pos hc]; ring
        simp [hc,bad hc,localFactor]
      simp [h,weight,moebius_eq_zero_of_not_squarefree h]
    symm
    apply sum_subset (Icc_subset_Icc (by decide : 1 ≤ 2) le_rfl)
    intro d hd hn
    have hd1 : d = 1 := by simp only [mem_Icc] at hd hn; omega
    simp [hd1,weight_one]
  rw [he,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun d hd => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hd).1
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (BadModulus.weight_bound h1 (h2.trans hu)) (abs_nonneg _)

end

#print axioms identity
#print axioms bad
#print axioms estimate
end GoldbachZfcReduction.ProductLow
