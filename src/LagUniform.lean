import LagTail

set_option autoImplicit false
namespace GoldbachZfcReduction.LagUniform
noncomputable section
open Finset Real Filter LineDiagonal LineFlip LineMoment DivisorTail SplitScale SplitGap RoughLevels LineRemote LagTrim
open scoped Classical

theorem total : ∀ᶠ X : ℕ in atTop, ∀ Y R U : ℕ, 1 ≤ U → U ≤ K X →
    LineDiagonal.diag X Y (pivot X) R (limit X 1) U * K X ≤ 112*(X:ℝ)^2*(log X)^16 := by
  filter_upwards [LineBudget.window] with X hw
  obtain ⟨hl,_,hx,hv,hs⟩ := hw
  have hp : 0 < log X := by linarith
  intro Y R U hU hu
  unfold LineDiagonal.diag
  apply le_trans (mul_le_mul_of_nonneg_right
    (sum_le_sum fun r hr => (LineDiagonal.row hr hl hU (hu.trans hx)
      ((Nat.mul_le_mul_left _ hu).trans (hs Y r hr)) R).trans
        (show 56*X*U*(log X)^5*tau r.2 ≤ 56*X*K X*(log X)^5*tau r.2 from
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by positivity)) (by positivity))
              (LagMoment.nonneg _))) (Nat.cast_nonneg _))
  rw [← mul_sum]
  have ht := LineBudget.count_tau hl Y (pivot X) (limit X 1)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity :
    0 ≤ 56*(X:ℝ)*(K X:ℝ)*(log X)^5)) (Nat.cast_nonneg (α:=ℝ) (K X))).trans
  convert mul_le_mul_of_nonneg_left hv (show 0 ≤ 112*(X:ℝ)*(log X)^6 by positivity) using 1 <;> ring

theorem estimate :
    ∀ᶠ X : ℕ in atTop, ∀ Y R U : ℕ, 1 ≤ U → U ≤ K X →
      let Z := pivot X
      let D := limit X 1
      |energy X Y Z R D U - 2 * far X Y Z R D U (cutoff X)| ≤
        336*(X:ℝ)^2/(log X)^4 := by
  filter_upwards [LagUniform.total,LineBudget.window,SplitGap.grows 20] with X h hw hk
  have hp : 0 < log X := by linarith [hw.1]
  have hup : (0:ℝ) < K X := by exact_mod_cast (show 0 < K X from hw.2.1)
  rw [show (log X)^(20:ℝ) = (log X)^20 by norm_cast] at hk
  have hh : (1+2*(cutoff X:ℝ))*(log X)^20 ≤ 3*K X := by
    have hv := (le_div_iff₀ (by positivity : 0 < (log X)^20)).mp
      (Nat.floor_le (by positivity : 0 ≤ (K X:ℝ)/(log X)^20))
    unfold cutoff
    linarith only [hk,hv]
  intro Y R U hU hu
  dsimp only
  apply (comparison ..).trans
  have hn : 0 ≤ LineDiagonal.diag X Y (pivot X) R (limit X 1) U :=
    sum_nonneg fun _ hr => mul_nonneg (wt_pos hr).le (sum_nonneg fun _ _ => sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (log X)^16 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hh hn,h Y R U hU hu]

theorem away : ∀ᶠ X : ℕ in atTop, ∀ Y R J U : ℕ, U ≤ K X →
    |far X Y (pivot X) R (limit X 1) U J -
      trim X Y (pivot X) R (limit X 1) U J (LagTail.limitG X)| ≤ 192*(X:ℝ)^2/(log X)^4 := by
  filter_upwards [LineBudget.window] with X hw
  obtain ⟨hl,hk,hx,_,hs⟩ := hw
  intro Y R J U hu
  have hp : 0 < log X := by linarith
  have ha : 0 < VaughanDivisors.H X := by unfold VaughanDivisors.H;linarith
  have hb := LagTrim.total (hu.trans hx) (Y:=Y) (Z:=pivot X) (D:=limit X 1)
    (fun r hr => (Nat.le_mul_of_pos_right _ hk).trans (hs _ _ hr)) R J (LagTail.limitG X)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (log X)^4 * VaughanDivisors.H X^(32:ℕ) by positivity)
  have h := mul_le_mul_of_nonneg_right (LagTail.scale hl) (abs_nonneg
    (far X Y (pivot X) R (limit X 1) U J -
      trim X Y (pivot X) R (limit X 1) U J (LagTail.limitG X)))
  linarith only [h.trans hb]

theorem energy_bound : ∀ᶠ X : ℕ in atTop, ∀ Y R U : ℕ, 1 ≤ U → U ≤ K X →
    |energy X Y (pivot X) R (limit X 1) U -
      2*trim X Y (pivot X) R (limit X 1) U (cutoff X) (LagTail.limitG X)| ≤
        720*(X:ℝ)^2/(log X)^4 := by
  filter_upwards [LagUniform.estimate,away] with X hs ht
  intro Y R U hU hu
  have hh := hs Y R U hU hu
  dsimp only at hh
  have hv := ht Y R (cutoff X) U hu
  rw [abs_le,div_eq_mul_inv] at hh hv ⊢
  constructor <;> linarith only [hh.1,hh.2,hv.1,hv.2]

end

#print axioms total
#print axioms estimate
#print axioms away
#print axioms energy_bound
end GoldbachZfcReduction.LagUniform
