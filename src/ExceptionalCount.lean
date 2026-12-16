import KernelSupport

/- The constant may be very large. It depends only on the exponent. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.ExceptionalCount
noncomputable section
open Finset KernelSupport SquareScales

theorem large {δ : ℝ} {N : ℕ} (hd : 0 < δ) (hN : (2:ℝ) ≤ (N:ℝ)^δ)
    (s : Finset ℕ) (hs : ∀ p ∈ s, N ≤ p) :
    (2:ℝ)^s.card ≤ (↑(∏ p ∈ s, p):ℝ)^δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [card_insert_of_not_mem ha,pow_succ',prod_insert ha,Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hu := hN.trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (show (N:ℝ) ≤ a by exact_mod_cast hs a (mem_insert_self _ _)) hd.le)
    exact mul_le_mul hu (ih fun p hp => hs p (mem_insert_of_mem hp)) (by positivity)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem count {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      ((exceptional m).card:ℝ) ≤ C * (↑(2*m:ℕ):ℝ)^δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((2:ℝ)^(1/δ))
  have h2 := Real.rpow_le_rpow (by positivity : 0 ≤ (2:ℝ)^(1/δ)) hN.le hd.le
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),div_mul_cancel₀ _ hd.ne',Real.rpow_one] at h2
  refine ⟨(2:ℝ)^N, by positivity, fun m hm => ?_⟩
  let s := (2*m).primeFactors
  let t := s.filter (fun p => p < N)
  have ht : t ⊆ s := filter_subset _ _
  have hn : t.card ≤ N := by
    rw [← card_range N]
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hs : ∀ p ∈ s \ t, N ≤ p := by
    intro p hp
    obtain ⟨h1,h0⟩ := mem_sdiff.mp hp
    exact le_of_not_gt fun h => h0 (mem_filter.mpr ⟨h1,h⟩)
  have hc : (exceptional m).card ≤ 2^s.card :=
    card_image_le.trans (le_of_eq (card_powerset s))
  have hp : (∏ p ∈ s \ t, p) ≤ 2*m := by
    apply Nat.le_of_dvd (by positivity)
    exact dvd_trans (prod_dvd_prod_of_subset _ _ _ (sdiff_subset (t:=t)))
      (Nat.prod_primeFactors_dvd _)
  calc
    _ ≤ (2:ℝ)^s.card := by exact_mod_cast hc
    _ = (2:ℝ)^t.card * 2^(s \ t).card := by
      rw [← pow_add,add_comm,card_sdiff_add_card_eq_card ht]
    _ ≤ _ := by
      apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hn) _ (by positivity) (by positivity)
      exact (large hd h2 _ hs).trans
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hp) hd.le)

theorem scaled :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X m : ℕ, 2 ≤ X → 0 < m → m ≤ X^2 →
      ((exceptional m).card:ℝ) ≤ C * root X (1/128) := by
  obtain ⟨C,hc,h⟩ := count (show (0:ℝ) < 1/384 by norm_num)
  refine ⟨C,hc,fun X m hx hm hu => (h m hm).trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
  have hk : 2*m ≤ X^3 := by rw [pow_succ']; exact Nat.mul_le_mul hx hu
  have he : (↑(2*m:ℕ):ℝ) ≤ (X:ℝ)^3 := by exact_mod_cast hk
  apply (Real.rpow_le_rpow (Nat.cast_nonneg _) he (by norm_num : (0:ℝ) ≤ 1/384)).trans
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _),root]
  norm_num

end

#print axioms large
#print axioms count
#print axioms scaled
end GoldbachZfcReduction.ExceptionalCount
