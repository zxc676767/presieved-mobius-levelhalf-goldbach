import PerronDecay

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Literal
noncomputable section
open Paper7Cut WeightedPan SquareTransfer ArithmeticFunction Finset Filter

/-- The moving endpoint as printed in the paper. Only the nonsquarefree terms
    remain. Congruence is written as divisibility of the nonnegative difference. -/
def printed (X Y : ℕ) :=
  ∑ e ∈ Icc 1 ((X-2)/(Y+1)), ∑ n ∈ Icc 1 (X-e*(Y+1)),
    if e ∣ X-n ∧ ¬ Squarefree (X-n) then
      -(vonMangoldt n * (moebius ((X-n)/e):ℝ) * Real.log ((X-n)/e:ℕ)) else 0

theorem identify {X Y : ℕ} (hY : 1 ≤ Y) : printed X Y = branch X Y := by
  unfold printed branch movingSum dual
  refine sum_congr rfl fun e he => ?_
  have hp := (mem_Icc.mp he).1
  have hh : 2 ≤ e*(Y+1) := by nlinarith
  have hs : Icc 1 (X-e*(Y+1)) = (Icc 1 (X-2)).filter (fun n => Y < (X-n)/e) := by
    ext n
    simp only [mem_filter,mem_Icc]
    by_cases hn : 1 ≤ n
    · rw [← moving X n e Y hn hp hY]
      tauto
    simp [hn]
  rw [hs,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : e ∣ X-n <;> by_cases hf : Squarefree (X-n) <;>
    by_cases hd : Y < (X-n)/e <;> simp [cell,weight,bad,h,hf,hd,mul_assoc]

theorem split (X Y : ℕ) (hY : 1 ≤ Y) :
    layer X ((X-2)/(Y+1)) Y =
      movingSum X Y (fun n => if Squarefree (X-n) then vonMangoldt n else 0) +
      printed X Y := by
  rw [identify hY,branch,layer,movingSum,movingSum,dual,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : Squarefree (X-n) <;> simp [bad,h]

theorem original_range :
    ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ Y : ℝ,
      (X:ℝ)^(1/3:ℝ) ≤ Y → Y ≤ max 2 (Real.sqrt X/(Real.log X)^(4*A+30)) →
        |printed X ⌊Y⌋₊| ≤ K*((X:ℝ)/(Real.log X)^A) := by
  intro A ha
  obtain ⟨K,hk,h⟩ := PerronDecay.theorem12.1.2.2.2 A ha
  refine ⟨K,hk,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with X hx hn
  intro he Y hlo hhi
  have h1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by
    rw [Nat.cast_one]
    exact (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)).trans hlo)
  rw [identify h1]
  exact hx he Y hlo hhi

end

#print axioms identify
#print axioms split
#print axioms original_range
end GoldbachZfcReduction.Paper7Literal
