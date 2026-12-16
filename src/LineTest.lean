import LineRemote

set_option autoImplicit false
namespace GoldbachZfcReduction.LineTest
noncomputable section
open Finset Real Filter LineRemote SplitScale SplitGap RoughLevels Paper7Point Asymptotics
open CollarPower (cut)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def Q (X : ℕ) (ε : ℝ) :=
  log X * energy X (cut X ε) (pivot X) (edge X) (limit X 1) (K X)
def V (X : ℕ) (ε : ℝ) :=
  log X * far X (cut X ε) (pivot X) (edge X) (limit X 1) (K X) (cutoff X)

def upper (f : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ X in evens, f X ≤ c * (X:ℝ)^2

theorem diff (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X in evens, ∀ ε : ℝ, |Q X ε - 2*V X ε| ≤ c * (X:ℝ)^2 := by
  rw [evens,Filter.eventually_inf_principal]
  filter_upwards [estimate,SplitScale.basic,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (336/c))] with X h hl ht
  intro _ ε
  have hp : 0 < log X := by linarith [hl.1]
  have h0 : 336/c ≤ log X := ht
  have he : 336 ≤ c*(log X)^3 := by
    have hh : log X ≤ (log X)^3 := le_self_pow₀ hl.1 (by decide)
    linarith only [(div_le_iff₀ hc).mp h0,mul_le_mul_of_nonneg_left hh hc.le]
  rw [Q,V,mul_left_comm 2,← mul_sub,abs_mul,abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left (h (cut X ε) (edge X)) hp.le).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (X:ℝ)^2 * log X by positivity)]

theorem equivalent (u : ℕ → ℝ) :
    upper (fun X => Q X (u X)) ↔ upper (fun X => V X (u X)) := by
  constructor
  · intro h c hc
    filter_upwards [h c hc,diff c hc] with X hq ht
    linarith only [hq,(abs_le.mp (ht (u X))).1]
  · intro h c hc
    filter_upwards [h (c/4) (by positivity),diff (c/2) (by positivity)] with X hv ht
    linarith only [hv,(abs_le.mp (ht (u X))).2]

theorem cancellation {u : ℕ → ℝ}
    (hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ 1/6)
    (hv : upper (fun X => V X (u X))) :
    (fun X => LineExact.value X (u X)) =o[evens] (fun X => (X:ℝ)) := by
  apply isLittleO_iff.mpr
  intro c hc
  have ht := (equivalent u).mpr hv (c^2/112) (by positivity)
  rw [evens,Filter.eventually_inf_principal] at ht ⊢
  filter_upwards [ht,hu,PowerReciprocal.bounded,SplitScale.basic] with X h hx hb hl
  intro he
  have hh := cs hl.1 (hb (u X) hx.1 hx.2) (pivot X) (edge X) (limit X 1) (K X)
  have hr := h he
  unfold Q at hr
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,LineExact.value]
  linarith only [hr,hh]

theorem sufficient {δ : ℝ} (hd : δ ≤ 1/6)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ δ → upper (fun X => V X ε)) :
    Paper7PowerMain.cubicLaw CollarPower.value 4 δ := by
  apply (LineExact.criterion hd).mpr
  intro ε h0 h1
  exact cancellation (u:=fun _ => ε) (Eventually.of_forall fun _ => ⟨h0.le,h1.trans hd⟩)
    (h ε h0 h1)

end

#print axioms diff
#print axioms equivalent
#print axioms cancellation
#print axioms sufficient
end GoldbachZfcReduction.LineTest
