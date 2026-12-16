import WeightedPan
import Mathlib.Data.Nat.Sqrt

/- Finite bounds for the exceptional powers in thm:sqful, thm:presieved.
   No distribution of primes is assumed. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.PrimePowerBudget
noncomputable section
open Finset ArithmeticFunction WeightedPan Paper7Cut

/-- Encode p^(2j) and p^(2j+1) by p^j and a bit. -/
def candidates (X : ℕ) :=
  let D := Icc 1 (Nat.sqrt X)
  D.image (fun y => X-y^2) ∪ D.image (fun y => X-y^2*y.minFac)

theorem count (X : ℕ) : (candidates X).card ≤ 2*Nat.sqrt X := by
  unfold candidates
  dsimp only
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  simp [Nat.card_Icc,two_mul]

theorem encode {p k X n : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hn : n ≤ X)
    (he : p^k = X-n) : n ∈ candidates X := by
  let j := k/2
  have hj : j ≠ 0 := by unfold j; omega
  have hm : p^j ∈ Icc 1 (Nat.sqrt X) := by
    rw [mem_Icc, Nat.le_sqrt', ← pow_mul]
    refine ⟨pow_pos hp.pos _,?_⟩
    have hi : j*2 ≤ k := by unfold j; omega
    exact (Nat.pow_le_pow_right hp.pos hi).trans (he.le.trans (Nat.sub_le _ _))
  by_cases hv : k = j*2
  · apply mem_union_left
    refine mem_image.mpr ⟨p^j,hm,?_⟩
    rw [← pow_mul, ← hv,he]
    omega
  · apply mem_union_right
    refine mem_image.mpr ⟨p^j,hm,?_⟩
    have ho : k = j*2+1 := by unfold j at *; omega
    rw [Nat.pow_minFac hj,hp.minFac_eq,← pow_mul,← pow_succ,← ho,he]
    omega

theorem prime_or_candidate {n X : ℕ} (hn : n ≤ X) (h : vonMangoldt (X-n) ≠ 0) :
    Nat.Prime (X-n) ∨ n ∈ candidates X := by
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp h)
  by_cases hk1 : k = 1
  · rw [hk1,pow_one] at he
    exact Or.inl (he ▸ hp)
  · exact Or.inr (encode hp (by omega) hn he)

theorem pointwise {X n : ℕ} (hn : n ∈ Icc 1 (X-2)) :
    vonMangoldt n * vonMangoldt (X-n) ≤ (Real.log X)^2 := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  have l (j : ℕ) (hp : 0 < j) (hu : j ≤ X) : vonMangoldt j ≤ Real.log X :=
    vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hu))
  rw [sq]
  exact mul_le_mul (l n h1 (by omega)) (l _ (by omega) (by omega)) vonMangoldt_nonneg
    (vonMangoldt_nonneg.trans (l n h1 (by omega)))

/-- A general support estimate for exceptional pairs. -/
theorem sparse (X : ℕ) (D : Finset ℕ) (B : ℝ) (hB : 0 ≤ B) (f : ℕ → ℝ)
    (hs : ∀ n ∈ Icc 1 (X-2), f n ≠ 0 → n ∈ D)
    (hb : ∀ n ∈ Icc 1 (X-2), |f n| ≤ B) :
    |∑ n ∈ Icc 1 (X-2), f n| ≤ (D.card : ℝ) * B := by
  let S := (Icc 1 (X-2)).filter (fun n => f n ≠ 0)
  have ht : S ⊆ D := fun n h => hs n (mem_filter.mp h).1 (mem_filter.mp h).2
  have he : ∑ n ∈ S, f n = ∑ n ∈ Icc 1 (X-2), f n := by
    apply sum_subset (filter_subset _ _)
    intro n hn hm
    by_contra h
    exact hm (mem_filter.mpr ⟨hn,h⟩)
  rw [← he]
  apply (abs_sum_le_sum_abs _ _).trans
  have hsum := sum_le_sum (s:=S) (fun n hn => hb n (mem_filter.mp hn).1)
  rw [sum_const,nsmul_eq_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card ht) hB)

theorem powers_estimate (X : ℕ) :
    |powers X| ≤ 2*(Nat.sqrt X : ℝ) * (Real.log X)^2 := by
  unfold powers
  refine le_trans (sparse X (candidates X) ((Real.log X)^2) (sq_nonneg _) _ ?_ ?_) ?_
  · intro n hn h
    rw [mul_assoc] at h
    obtain ⟨p,k,hp,hk,he⟩ := power_support (right_ne_zero_of_mul h)
    obtain ⟨_,_⟩ := mem_Icc.mp hn
    exact encode hp hk (by omega) he
  · intro n hn
    by_cases h : Squarefree (X-n)
    · simpa [bad,h] using sq_nonneg (Real.log X)
    · rw [bad,if_neg h,mul_one,abs_of_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)]
      exact pointwise hn
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast count X) (sq_nonneg _)

/-- Prime preservation with a small-prime cutoff. Only values on prime powers matter. -/
theorem weighted_preservation (X T : ℕ) (W : ℕ → ℝ)
    (large : ∀ p : ℕ, p.Prime → T < p → W p = 1)
    (bounded : ∀ m : ℕ, IsPrimePow m → 0 ≤ W m ∧ W m ≤ 4) :
    |(∑ n ∈ Icc 1 (X-2), (vonMangoldt n * W (X-n)) * vonMangoldt (X-n)) - R X| ≤
    (2*(Nat.sqrt X : ℝ) + T) * (3 * (Real.log X)^2) := by
  let D := candidates X ∪ (Icc 1 T).image (fun p => X-p)
  have hcard : D.card ≤ 2*Nat.sqrt X + T := by
    apply (card_union_le _ _).trans
    exact Nat.add_le_add (count X) (card_image_le.trans (by simp [Nat.card_Icc]))
  rw [remove_end,← sum_sub_distrib]
  refine le_trans (sparse X D (3*(Real.log X)^2) (by positivity) _ ?_ ?_) ?_
  · intro n hn h
    obtain ⟨_,_⟩ := mem_Icc.mp hn
    have hm : vonMangoldt (X-n) ≠ 0 := by intro he; simp [he] at h
    rcases prime_or_candidate (by omega : n ≤ X) hm with hp|hp
    · by_cases ht : T < X-n
      · simp [large _ hp ht] at h
      · exact mem_union_right _ (mem_image.mpr ⟨X-n,mem_Icc.mpr ⟨hp.pos,by omega⟩,by omega⟩)
    · exact mem_union_left _ hp
  · intro n hn
    by_cases hm : vonMangoldt (X-n) = 0
    · simp [hm]; positivity
    have hh := bounded _ (vonMangoldt_ne_zero_iff.mp hm)
    have hb : |W (X-n)-1| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    rw [show vonMangoldt n * W (X-n) * vonMangoldt (X-n) - vonMangoldt n * vonMangoldt (X-n) =
          (W (X-n)-1) * (vonMangoldt n * vonMangoldt (X-n)) by ring,
        abs_mul,abs_of_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)]
    exact mul_le_mul hb (pointwise hn) (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) (by norm_num)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end

#print axioms count
#print axioms encode
#print axioms prime_or_candidate
#print axioms pointwise
#print axioms sparse
#print axioms powers_estimate
#print axioms weighted_preservation
end GoldbachZfcReduction.PrimePowerBudget
