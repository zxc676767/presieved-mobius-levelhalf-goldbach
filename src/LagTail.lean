import LagTrim

set_option autoImplicit false
namespace GoldbachZfcReduction.LagTail
noncomputable section
open Finset Real Filter LagTrim SplitScale SplitGap RoughLevels LineRemote Paper7Point CollarPower
open scoped Classical

def limitG (X : ℕ) := ⌈(VaughanDivisors.H X)^40⌉₊

theorem scale {X : ℕ} (hl : 1 ≤ log X) :
    (log X)^8*VaughanDivisors.H X^(32:ℕ) ≤ (limitG X:ℝ) := by
  have hh : log X ≤ VaughanDivisors.H X := by unfold VaughanDivisors.H;linarith
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hh 8)
    (pow_nonneg (VaughanDivisors.hpos X) 32)).trans
  rw [← pow_add]
  exact Nat.le_ceil _

theorem bound : ∀ᶠ X : ℕ in atTop, ∀ Y R J : ℕ,
    |far X Y (pivot X) R (limit X 1) (K X) J -
      trim X Y (pivot X) R (limit X 1) (K X) J (limitG X)| ≤ 192*(X:ℝ)^2/(log X)^4 := by
  filter_upwards [LineBudget.window] with X hw
  obtain ⟨hl,hk,hx,_,hs⟩ := hw
  intro Y R J
  have hp : 0 < log X := by linarith
  have ha : 0 < VaughanDivisors.H X := by unfold VaughanDivisors.H;linarith
  have hb := LagTrim.total hx (Y:=Y) (Z:=pivot X) (D:=limit X 1)
    (fun r hr => (Nat.le_mul_of_pos_right _ hk).trans (hs _ _ hr)) R J (limitG X)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (log X)^4 * VaughanDivisors.H X^(32:ℕ) by positivity)
  have h := mul_le_mul_of_nonneg_right (scale hl) (abs_nonneg
    (far X Y (pivot X) R (limit X 1) (K X) J -
      trim X Y (pivot X) R (limit X 1) (K X) J (limitG X)))
  linarith only [h.trans hb]

theorem energy_bound : ∀ᶠ X : ℕ in atTop, ∀ Y R : ℕ,
    |energy X Y (pivot X) R (limit X 1) (K X) -
      2*trim X Y (pivot X) R (limit X 1) (K X) (cutoff X) (limitG X)| ≤
        720*(X:ℝ)^2/(log X)^4 := by
  filter_upwards [LineRemote.estimate,bound] with X hs ht
  intro Y R
  have hh := hs Y R
  dsimp only at hh
  have hv := ht Y R (cutoff X)
  rw [abs_le,div_eq_mul_inv] at hh hv ⊢
  constructor <;> linarith only [hh.1,hh.2,hv.1,hv.2]

def value (X : ℕ) (ε : ℝ) :=
  log X * trim X (CollarPower.cut X ε) (pivot X) (edge X) (limit X 1) (K X) (cutoff X) (limitG X)

theorem diff (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X in evens, ∀ ε : ℝ, |LineTest.V X ε - value X ε| ≤ c * (X:ℝ)^2 := by
  rw [evens,Filter.eventually_inf_principal]
  filter_upwards [bound,SplitScale.basic,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (192/c))] with X h hl ht
  intro _ ε
  have hp : 0 < log X := by linarith [hl.1]
  have h0 : 192/c ≤ log X := ht
  have he : 192 ≤ c*(log X)^3 := by
    have hh : log X ≤ (log X)^3 := le_self_pow₀ hl.1 (by decide)
    linarith only [(div_le_iff₀ hc).mp h0,mul_le_mul_of_nonneg_left hh hc.le]
  rw [LineTest.V,value,← mul_sub,abs_mul,abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left (h (CollarPower.cut X ε) (edge X) (cutoff X)) hp.le).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (X:ℝ)^2 * log X by positivity)]

theorem equivalent (u : ℕ → ℝ) :
    LineTest.upper (fun X => LineTest.Q X (u X)) ↔
      LineTest.upper (fun X => value X (u X)) := by
  rw [LineTest.equivalent]
  constructor
  · intro h c hc
    filter_upwards [h (c/2) (by positivity),diff (c/2) (by positivity)] with X hv ht
    linarith only [hv,(abs_le.mp (ht (u X))).1]
  · intro h c hc
    filter_upwards [h (c/2) (by positivity),diff (c/2) (by positivity)] with X hv ht
    linarith only [hv,(abs_le.mp (ht (u X))).2]

theorem sufficient {δ : ℝ} (hd : δ ≤ 1/6)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ δ → LineTest.upper (fun X => value X ε)) :
    Paper7PowerMain.cubicLaw CollarPower.value 4 δ := by
  apply LineTest.sufficient hd
  intro ε h0 he
  exact (LineTest.equivalent (fun _ => ε)).mp
    ((equivalent (fun _ => ε)).mpr (h ε h0 he))

end

#print axioms scale
#print axioms bound
#print axioms energy_bound
#print axioms diff
#print axioms equivalent
#print axioms sufficient
end GoldbachZfcReduction.LagTail
