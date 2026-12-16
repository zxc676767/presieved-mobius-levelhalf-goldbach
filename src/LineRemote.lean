import LineDiagonal
import LineEnergy
import LineExact

set_option autoImplicit false
namespace GoldbachZfcReduction.LineRemote
noncomputable section
open Finset Real Filter LineFlip LineMoment LineSequence LineEnergy LineDiagonal SplitScale SplitGap RoughLevels
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def energy (X Y Z R D U : ℕ) :=
  ∑ r ∈ rows X Y Z D, wt r * (∑ j ∈ range (size X Y Z R D r),
    term X Y Z R D (err U) r j)^2

def far (X Y Z R D U J : ℕ) :=
  ∑ r ∈ rows X Y Z D, wt r * distant (size X Y Z R D r) (term X Y Z R D (err U) r) J

theorem cs {X Y : ℕ} (hl : 1 ≤ log X) (hb : PowerReciprocal.sumInv X Y ≤ 56) (Z R D U : ℕ) :
    LineExact.total X Y Z R D U ^ 2 ≤ 112 * log X * energy X Y Z R D U := by
  apply (weighted (rows X Y Z D) wt (fun r => ∑ j ∈ range (size X Y Z R D r),
    term X Y Z R D (err U) r j) (fun _ hr => wt_pos hr)).trans
  exact mul_le_mul_of_nonneg_right (LineBudget.reciprocal hl hb Z D)
    (sum_nonneg fun _ hr => mul_nonneg (wt_pos hr).le (sq_nonneg _))

theorem comparison (X Y Z R D U J : ℕ) :
    |energy X Y Z R D U - 2*far X Y Z R D U J| ≤
      (1+2*J) * LineDiagonal.diag X Y Z R D U := by
  rw [energy,far,mul_sum,← sum_sub_distrib,LineDiagonal.diag,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun r hr => ?_
  rw [mul_left_comm 2,← mul_sub,abs_mul,abs_of_nonneg (wt_pos hr).le,mul_left_comm (1+2*(J:ℝ))]
  exact mul_le_mul_of_nonneg_left (discard ..) (wt_pos hr).le

def cutoff (X : ℕ) := ⌊(K X:ℝ)/(log X)^20⌋₊

theorem gap_grows (A : ℝ) : ∀ᶠ X : ℕ in atTop, (log X)^A ≤ (cutoff X:ℝ) := by
  filter_upwards [SplitGap.grows (A+21),SplitGap.grows 21,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)] with X hg hk hl
  have hx : 2 ≤ log X := hl
  have hp : 0 < log X := by linarith
  have h1 : (log X)^(A+21) = (log X)^A*(log X)^20 * log X := by
    rw [rpow_add hp,show (log X)^(21:ℝ) = (log X)^21 by norm_cast,pow_succ,mul_assoc]
  rw [h1] at hg
  rw [show (log X)^(21:ℝ) = (log X)^21 by norm_cast,pow_succ] at hk
  have h2 : (log X)^A+1 ≤ (K X:ℝ)/(log X)^20 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hg,hk,mul_le_mul_of_nonneg_left hx
      (by positivity : 0 ≤ (log X)^A*(log X)^20),
      mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (log X)^20)]
  unfold cutoff
  linarith [Nat.lt_floor_add_one ((K X:ℝ)/(log X)^20)]

theorem estimate :
    ∀ᶠ X : ℕ in atTop, ∀ Y R : ℕ,
      let Z := pivot X
      let D := limit X 1
      |energy X Y Z R D (K X) - 2 * far X Y Z R D (K X) (cutoff X)| ≤
        336*(X:ℝ)^2/(log X)^4 := by
  filter_upwards [LineDiagonal.total,LineBudget.window,SplitGap.grows 20] with X h hw hk
  have hp : 0 < log X := by linarith [hw.1]
  have hu : (0:ℝ) < K X := by exact_mod_cast (show 0 < K X from hw.2.1)
  rw [show (log X)^(20:ℝ) = (log X)^20 by norm_cast] at hk
  have hh : (1+2*(cutoff X:ℝ))*(log X)^20 ≤ 3*K X := by
    have hv := (le_div_iff₀ (by positivity : 0 < (log X)^20)).mp
      (Nat.floor_le (by positivity : 0 ≤ (K X:ℝ)/(log X)^20))
    unfold cutoff
    linarith only [hk,hv]
  intro Y R
  dsimp only
  apply (comparison ..).trans
  have hn : 0 ≤ LineDiagonal.diag X Y (pivot X) R (limit X 1) (K X) :=
    sum_nonneg fun _ hr => mul_nonneg (wt_pos hr).le (sum_nonneg fun _ _ => sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (log X)^16 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hh hn,h Y R]

end

#print axioms cs
#print axioms comparison
#print axioms gap_grows
#print axioms estimate
end GoldbachZfcReduction.LineRemote
