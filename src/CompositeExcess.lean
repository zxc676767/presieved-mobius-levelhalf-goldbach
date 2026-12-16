import DeletedEndpoints

/- Paper 7, eq:composite-excess. Keep the proper powers and the short end
   as separate terms, so no estimate for R(X) enters the result. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.CompositeExcess
noncomputable section
open Finset ArithmeticFunction Paper7Cut WeightedPan ProperMass DeletedEndpoints

def high (X Y : ℕ) : ℝ := ∑ e ∈ Icc 2 (dual X Y), S2 X e (X-e*(Y+1))

def comp (X : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 (X-2)).filter (fun n => ¬ Nat.Prime (X-n)),
    vonMangoldt n * (moebius (X-n) : ℝ) * Real.log (X-n : ℕ)

def tail (X Y : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (X-2), if X-n ≤ Y then vonMangoldt n * weight (X-n) else 0

theorem first_cell (m Y : ℕ) :
    cell m 1 Y = vonMangoldt m - proper m +
      (if ¬ m.Prime then weight m else 0) - (if m ≤ Y then weight m else 0) := by
  have hc : cell m 1 Y = weight m - (if m ≤ Y then weight m else 0) := by
    by_cases h : Y < m
    · simp [cell,h,not_le.mpr h]
    · simp [cell,h,le_of_not_gt h]
  rw [hc]
  by_cases hp : m.Prime
  · simp [proper,bad,hp,hp.squarefree,weight,moebius_apply_prime hp,vonMangoldt_apply_prime hp]
  · have he : proper m = vonMangoldt m := by
      by_cases h : Squarefree m
      · have hz : ¬ IsPrimePow m := fun hpp =>
          hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨h,hpp⟩)
        simp [proper,vonMangoldt_eq_zero_iff.mpr hz]
      · simp [proper,bad,h]
    rw [he,sub_self,zero_add,if_pos hp]

theorem first_layer {X Y : ℕ} (hy : 1 ≤ Y) :
    S2 X 1 (X-1*(Y+1)) = R X - powers X - comp X - tail X Y := by
  change move X Y 1 (fun n => vonMangoldt n) = _
  rw [move_eq X Y 1 hy le_rfl,remove_end,powers,comp,sum_filter,tail,
    ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [first_cell,proper,weight]
  split_ifs <;> ring

/-- Exact signed formula. No analytic hypothesis or coprimality restriction. -/
theorem exact_excess {X Y : ℕ} (hy : 1 ≤ Y) (he : 1 ≤ dual X Y) :
    comp X = S1 X Y + high X Y - powers X - tail X Y := by
  have hs : Icc 1 (dual X Y) = insert 1 (Icc 2 (dual X Y)) := by
    ext n
    simp only [mem_Icc,mem_insert]
    omega
  have h := pan X Y hy
  change R X = S1 X Y + ∑ e ∈ Icc 1 (dual X Y), S2 X e (X-e*(Y+1)) at h
  rw [hs,sum_insert (by simp),first_layer hy] at h
  unfold high
  linarith

theorem tail_bound {X Y : ℕ} (hx : 1 ≤ X) :
    |tail X Y| ≤ (Y:ℝ)*(Real.log X)^2 := by
  let D := (Icc 1 Y).image (fun j => X-j)
  have hD : D.card ≤ Y := card_image_le.trans (by simp [Nat.card_Icc])
  unfold tail
  refine le_trans (PrimePowerBudget.sparse X D ((Real.log X)^2) (sq_nonneg _) _ ?_ ?_) ?_
  · intro n hn h
    obtain ⟨_,_⟩ := mem_Icc.mp hn
    by_cases he : X-n ≤ Y
    · exact mem_image.mpr ⟨X-n,mem_Icc.mpr ⟨by omega,he⟩,by omega⟩
    · simp [he] at h
  · intro n hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    split
    · have hl : 0 ≤ Real.log (X-n : ℕ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ X-n by omega))
      have hu : Real.log (X-n : ℕ) ≤ Real.log X :=
        Real.log_le_log (by exact_mod_cast (show 0 < X-n by omega))
          (by exact_mod_cast (Nat.sub_le X n))
      have hm : |(moebius (X-n) : ℝ)| ≤ 1 := by
        exact_mod_cast (abs_moebius_le_one (n:=X-n))
      rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg,weight,abs_neg,abs_mul,
          abs_of_nonneg hl,sq]
      exact mul_le_mul (log_bound hn1 (by omega))
        ((mul_le_of_le_one_left hl hm).trans hu) (mul_nonneg (abs_nonneg _) hl)
        (Real.log_nonneg (by exact_mod_cast hx))
    · simpa using sq_nonneg (Real.log X)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (sq_nonneg _)

theorem excess_bound {X Y : ℕ} (hx : 1 ≤ X) (hy : 1 ≤ Y) (he : 1 ≤ dual X Y) :
    |comp X - (S1 X Y + high X Y)| ≤
        8*Real.log 2*(Nat.sqrt X:ℝ)*Real.log X + Y*(Real.log X)^2 := by
  have hp : 0 ≤ powers X := by
    unfold powers
    exact sum_nonneg fun n _ => by
      rw [mul_assoc]
      exact mul_nonneg vonMangoldt_nonneg (ProperMass.nonneg _)
  rw [exact_excess hy he]
  have h1 := powers_sharp X hx
  have h2 := abs_le.mp (tail_bound (Y:=Y) hx)
  rw [abs_le]
  constructor <;> linarith

theorem dual_pos {X Y : ℕ} (hx : 9 ≤ X) (hy : Y ≤ Nat.sqrt X) :
    1 ≤ dual X Y := by
  have h1 : Y^2 ≤ X := Nat.le_sqrt'.mp hy
  rw [dual,Nat.le_div_iff_mul_le (by omega : 0 < Y+1),one_mul]
  have h2 : Y+3 ≤ X := by nlinarith
  omega

end

#print axioms first_cell
#print axioms first_layer
#print axioms exact_excess
#print axioms tail_bound
#print axioms excess_bound
#print axioms dual_pos
end GoldbachZfcReduction.CompositeExcess
