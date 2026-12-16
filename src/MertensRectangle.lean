import MertensIdentity

/- The split D = X/(Z+1) handles the boundary without a remainder.
   No assumption that X is divisible by a cutoff is made. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.MertensRectangle
noncomputable section
open Finset LogMoment MertensIdentity

def row (g : ℕ → ℝ) (X D : ℕ) :=
  ∑ d ∈ Icc 1 D, mu d * partialSum g (X/d)
def column (g : ℕ → ℝ) (X D Z : ℕ) :=
  ∑ k ∈ Icc 1 Z, g k * (S (X/k)-S D)

theorem left {X D Z k : ℕ} (he : D = X/(Z+1)) (hk : k ∈ Icc 1 Z) :
    D ≤ X/k := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hk
  rw [he]
  exact Nat.div_le_div_left (by omega) h1

theorem right {X D Z d : ℕ} (he : D = X/(Z+1)) (hd : D < d) :
    X/d ≤ Z := by
  by_contra! h
  have hp : 0 < d := by omega
  have h1 := (Nat.le_div_iff_mul_le hp).mp (show Z+1 ≤ X/d from h)
  rw [mul_comm] at h1
  rw [he] at hd
  exact (not_le_of_gt hd) ((Nat.le_div_iff_mul_le (Nat.succ_pos Z)).mpr h1)

theorem split_sum {X D Z : ℕ} (he : D = X/(Z+1)) (g : ℕ → ℝ) :
    row g X X = row g X D + column g X D Z := by
  have hu : D ≤ X := by rw [he]; exact Nat.div_le_self _ _
  let s := Icc 1 X \ Icc 1 D
  have ha : ∀ d ∈ s, (Icc 1 Z).filter (fun k => d ≤ X/k) = Icc 1 (X/d) := by
    intro d hd
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hd
    rw [mem_Icc] at h1 h2
    have ht := right he (by omega : D < d)
    ext k
    rw [mem_filter,mem_Icc,mem_Icc]
    by_cases hk : 1 ≤ k
    · rw [Nat.le_div_iff_mul_le hk,Nat.le_div_iff_mul_le h1.1,mul_comm d k]
      constructor
      · exact fun h => ⟨hk,h.2⟩
      · intro h
        exact ⟨⟨hk,((Nat.le_div_iff_mul_le h1.1).mpr h.2).trans ht⟩,h.2⟩
    · simp [hk]
  have hb : ∀ k ∈ Icc 1 Z, s.filter (fun d => d ≤ X/k) = Icc 1 (X/k) \ Icc 1 D := by
    intro k _
    have := Nat.div_le_self X k
    ext d
    simp only [s,mem_sdiff,mem_filter,mem_Icc]
    omega
  rw [add_comm,← sub_eq_iff_eq_add,row,row,← sum_sdiff_eq_sub (Icc_subset_Icc_right hu)]
  calc
    _ = ∑ d ∈ s, ∑ k ∈ Icc 1 Z, if d ≤ X/k then g k * mu d else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter,ha d hd,← sum_mul,partialSum,mul_comm]
    _ = _ := by
      rw [sum_comm,column]
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_filter,hb k hk,← mul_sum,sum_sdiff_eq_sub (Icc_subset_Icc_right (left he hk))]
      rfl

end

#print axioms left
#print axioms right
#print axioms split_sum
end GoldbachZfcReduction.MertensRectangle
