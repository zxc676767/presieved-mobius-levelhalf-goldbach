import TriMono
import TriTest

set_option autoImplicit false
namespace GoldbachZfcReduction.TriEndpoint
noncomputable section
open Finset Real Filter TriCut TriTest SplitScale RoughLevels Paper7Point
open scoped Classical

theorem negligible {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop,
      (log X)^5 * ((X:ℝ)^2/(log X)^(6:ℝ)) ≤ c*(X:ℝ)^2 := by
  filter_upwards [SplitScale.basic,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1/c))] with X hl ht
  have hp : 0 < log X := by linarith [hl.1]
  have hh : 1/c ≤ log X := ht
  rw [show (log X)^(6:ℝ) = (log X)^6 by norm_cast,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hh)
    (show 0 ≤ (X:ℝ)^2 * (log X)^5 by positivity)]

def uniform (δ : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ X : ℕ in evens, ∀ ε : ℝ, ε ≤ δ → ∀ k ∈ grid X,
    |(log X)^5 * (TriTest.count X ε (PairMesh.gap X*k):ℝ)| ≤ c*(X:ℝ)^2

theorem endpoint (δ : ℝ) : TriTest.test δ ↔ uniform δ := by
  constructor
  · intro h c hc
    have hh := h (c/2) (by positivity)
    rw [evens,Filter.eventually_inf_principal] at hh ⊢
    filter_upwards [hh,TriMono.upper 6,TriMono.lower 6,negligible (c:=c/2) (by positivity),
      eventually_ge_atTop 1] with X ht hu hl he hx
    intro hX ε hε k hk
    let t := PairMesh.gap X*k
    have hs := hu _ _ (edge X) t (SplitPoint.decreasing hx hε) chosen standard
    have hn := hl (CollarPower.cut X ε) (edge X) t chosen standard
    rw [exact_sum,exact_sum] at hs
    rw [exact_sum] at hn
    have hp : 0 ≤ (log X)^5 := pow_nonneg (log_natCast_nonneg _) _
    have hv := ht hX k hk
    unfold TriTest.count at hv ⊢
    unfold t at hs hn
    rw [abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hn hp,he,mul_nonneg hc.le (sq_nonneg (X:ℝ))]
    · linarith only [mul_le_mul_of_nonneg_left hs hp,hv,he]
  · intro h c hc
    filter_upwards [h c hc] with X ht
    exact fun k hk => (le_abs_self _).trans (ht δ le_rfl k hk)

theorem sufficient {δ : ℝ} (hd : δ ≤ 1/6) (h : TriTest.test δ) :
    Paper7PowerMain.cubicLaw CollarPower.value 4 δ := by
  apply TriTest.sufficient hd
  intro ε _ hε c hc
  filter_upwards [(endpoint δ).mp h c hc] with X ht
  exact fun k hk => (le_abs_self _).trans (ht ε hε k hk)

end

#print axioms negligible
#print axioms endpoint
#print axioms sufficient
end GoldbachZfcReduction.TriEndpoint
