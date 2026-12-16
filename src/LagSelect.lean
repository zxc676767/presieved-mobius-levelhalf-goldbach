import LagUniform
import LagReduced
import LagChoice

set_option autoImplicit false
namespace GoldbachZfcReduction.LagSelect
noncomputable section
open Finset Real Filter LineRemote SplitScale SplitGap RoughLevels Paper7Point Asymptotics
open scoped Classical

def score (X : ℕ) (ε : ℝ) (U : ℕ) :=
  log X * LagReduced.corr X (CollarPower.cut X ε) (pivot X) (edge X) (limit X 1)
    U (cutoff X) (LagTail.limitG X)

def choice (ε : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ X : ℕ in evens,
    ∃ U : ℕ, 1 ≤ U ∧ U ≤ K X ∧ score X ε U ≤ c*(X:ℝ)^2

theorem estimate (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in evens, ∀ ε : ℝ, ∀ U : ℕ, 1 ≤ U → U ≤ K X →
      |log X * energy X (CollarPower.cut X ε) (pivot X) (edge X) (limit X 1) U -
        2*score X ε U| ≤ c*(X:ℝ)^2 := by
  rw [evens,Filter.eventually_inf_principal]
  filter_upwards [LagUniform.energy_bound,SplitScale.basic,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (720/c))] with X h hl ht
  intro _ ε U hk hu
  have hp : 0 < log X := by linarith [hl.1]
  have h0 : 720/c ≤ log X := ht
  have he : 720 ≤ c*(log X)^3 := by
    have hh : log X ≤ (log X)^3 := le_self_pow₀ hl.1 (by decide)
    linarith only [(div_le_iff₀ hc).mp h0,mul_le_mul_of_nonneg_left hh hc.le]
  rw [score,LagReduced.exact_sum,mul_left_comm 2,← mul_sub,abs_mul,abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left (h (CollarPower.cut X ε) (edge X) U hk hu) hp.le).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (X:ℝ)^2 * log X by positivity)]

theorem cancel {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) (h : choice ε) :
    (fun X => SplitPoint.longSum X ε) =o[evens] (fun X => (X:ℝ)) := by
  apply isLittleO_iff.mpr
  intro c hc
  let t := c^2 / 1344
  have ht : 0 < t := by unfold t; positivity
  have hb : ∀ᶠ X : ℕ in evens, 1 ≤ log X ∧ PowerReciprocal.sumInv X (CollarPower.cut X ε) ≤ 56 := by
    rw [evens,Filter.eventually_inf_principal]
    filter_upwards [PowerReciprocal.bounded,SplitScale.basic] with X hu hs
    exact fun _ => ⟨hs.1,hu ε h0 h1⟩
  filter_upwards [h t ht,estimate t ht,hb,LagChoice.small (c/2) (by positivity)] with X hv he hm hs
  obtain ⟨U,hk,hu,hv⟩ := hv
  have hh := cs hm.1 hm.2 (pivot X) (edge X) (limit X 1) U
  have ha := (abs_le.mp (he ε U hk hu)).2
  have hx : |LineExact.total X (CollarPower.cut X ε) (pivot X) (edge X) (limit X 1) U| ≤
      c/2*(X:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    unfold t at ha hv
    linarith only [hh,ha,hv]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast]
  have ht' := abs_add_le
    (SplitPoint.longSum X ε - LineExact.total X (CollarPower.cut X ε) (pivot X) (edge X) (limit X 1) U)
    (LineExact.total X (CollarPower.cut X ε) (pivot X) (edge X) (limit X 1) U)
  rw [sub_add_cancel] at ht'
  linarith only [ht',hx,hs ε h0 h1 U hk hu]

theorem sufficient {δ : ℝ} (hd : δ ≤ 1/6)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ δ → choice ε) :
    Paper7PowerMain.cubicLaw CollarPower.value 4 δ := by
  apply (SplitPoint.criterion hd).mpr
  exact fun ε h0 h1 => cancel h0.le (h1.trans hd) (h ε h0 h1)

theorem fixed {δ : ℝ} (hd : δ ≤ 1/6)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ δ → LineTest.upper (fun X => score X ε 1)) :
    Paper7PowerMain.cubicLaw CollarPower.value 4 δ := by
  apply sufficient hd
  intro ε h0 h1 c hc
  have hk : ∀ᶠ X : ℕ in evens, 1 ≤ K X := by
    rw [evens,Filter.eventually_inf_principal]
    filter_upwards [LineBudget.window] with X hw
    exact fun _ => hw.2.1
  filter_upwards [hk,h ε h0 h1 c hc] with X hx hu
  exact ⟨1,le_rfl,hx,hu⟩

end

#print axioms estimate
#print axioms cancel
#print axioms sufficient
#print axioms fixed
end GoldbachZfcReduction.LagSelect
