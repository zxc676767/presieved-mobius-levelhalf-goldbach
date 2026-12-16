import PairAbel
import PairScale

set_option autoImplicit false
namespace GoldbachZfcReduction.PairSingle
noncomputable section
open Finset Real Filter LineFlip LineSequence LineMoment SplitScale RoughLevels Paper7Point Asymptotics
open scoped Classical

theorem bounded (X Y Z R D t : ℕ) (r : ℕ × ℕ) (i : ℕ) :
    |PairPrefix.truncated X Y Z R D t r i| ≤ 1 := by
  unfold PairPrefix.truncated
  split
  · exact PairPure.bounded ..
  simp

theorem cs {X Y : ℕ} (hl : 1 ≤ log X) (hb : PowerReciprocal.sumInv X Y ≤ 56) (Z R D u t : ℕ) :
    (PairPrefix.sum X Y Z R D u t)^2 ≤
      112*log X*PairEnergy.norm X Y Z R D (PairPrefix.truncated X Y Z R D t) := by
  rw [PairPrefix.row_sum,PairEnergy.norm]
  apply (LineEnergy.weighted (rows X Y Z D) wt (fun r => if u < r.2 then
    ∑ i ∈ range (size X Y Z R D r), PairPrefix.truncated X Y Z R D t r i else 0)
      (fun _ hr => wt_pos hr)).trans
  apply mul_le_mul (LineBudget.reciprocal hl hb Z D) _
    (sum_nonneg fun _ hr => mul_nonneg (wt_pos hr).le (sq_nonneg _)) (by positivity)
  refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (wt_pos hr).le
  split
  · exact le_rfl
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact sq_nonneg _

def F (X : ℕ) (ε : ℝ) (t : ℕ) :=
  let Y := CollarPower.cut X ε
  PairEnergy.cross X Y (pivot X) (edge X) (limit X 1) (LagTail.limitG X)
    (PairPrefix.truncated X Y (pivot X) (edge X) (limit X 1) t)

def test (ε : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ X : ℕ in evens, ∀ t ≤ X, (log X)^5 * F X ε t ≤ c*(X:ℝ)^2

theorem cancel {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) (h : test ε) :
    (fun X => SplitPoint.longSum X ε) =o[evens] (fun X => (X:ℝ)) := by
  apply isLittleO_iff.mpr
  intro c hc
  let a := c^2 / 5376
  have ha : 0 < a := by unfold a; positivity
  have hv := h a ha
  rw [evens,Filter.eventually_inf_principal] at hv ⊢
  filter_upwards [hv,PairScale.small ha,PowerReciprocal.bounded,SplitScale.basic] with X hX hE hB hl
  intro hx
  have hp : 0 < log X := by linarith [hl.1]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast,SplitPoint.longSum]
  apply le_trans (b:=4*(c*X/(4*(log X)^2))*(log X)^2)
  · apply PairAbel.bound hx
    intro u t ht
    have he := hE (CollarPower.cut X ε) (edge X)
      (PairPrefix.truncated X (CollarPower.cut X ε) (pivot X) (edge X) (limit X 1) t)
      (fun _ _ => bounded ..) (hX hx t ht)
    have hs := cs hl.1 (hB ε h0 h1) (pivot X) (edge X) (limit X 1) u t
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs]
    unfold a at he
    linarith only [he,mul_le_mul_of_nonneg_right hs (show 0 ≤ 16*(log X)^4 by positivity)]
  · exact le_of_eq (by field_simp; ring)

theorem sufficient {δ : ℝ} (hd : δ ≤ 1/6)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ δ → test ε) :
    Paper7PowerMain.cubicLaw CollarPower.value 4 δ := by
  apply (SplitPoint.criterion hd).mpr
  exact fun ε h0 h1 => cancel h0.le (h1.trans hd) (h ε h0 h1)

end

#print axioms bounded
#print axioms cs
#print axioms cancel
#print axioms sufficient
end GoldbachZfcReduction.PairSingle
