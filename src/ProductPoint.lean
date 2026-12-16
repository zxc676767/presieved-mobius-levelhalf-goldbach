import ProductLevel
import ProductFlip
import Paper7Separated

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductPoint
noncomputable section
open Filter Finset Real Asymptotics UniformTransfer ProductFlip RoughLevels
open Paper7Point DualCounting CollarPower
open Paper7PowerCut (coeff)
open Paper7PowerMain (cubicLaw)
open Paper7Separated (correlation)
open scoped Classical

def remainder (A : ℝ) (X : ℕ) (ε : ℝ) := flipped X (cut X ε) (limit X A)
def cancellation (A ε : ℝ) : Prop :=
  (fun X => remainder A X ε) =o[evens] (fun X => (X:ℝ))

theorem compare {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → |DualMean.residual X ε - remainder A X ε| ≤ K*scale X A := by
  obtain ⟨K,hk,hK⟩ := ProductLevel.expansion ha
  refine ⟨K,hk.le,?_⟩
  filter_upwards [hK,ProductLevel.available ha] with X h hv
  intro he ε h0 h1
  rw [remainder,ProductFlip.identify]
  exact h he ε h0 h1 _ hv.1 le_rfl

theorem model_error {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → |model ε X - remainder A X ε| ≤ K*scale X A := by
  obtain ⟨K,hk,hK⟩ := ProductPoint.compare ha
  obtain ⟨B,hb,hB⟩ := ShiftBridge.pointwise ha
  refine ⟨B+K,by positivity,?_⟩
  filter_upwards [hK,hB,absorb A] with X h hv hx
  intro he ε h0 h1
  have hm : X ∈ block X := mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨by unfold half; have := hx.1; omega,le_rfl⟩,he⟩
  rw [add_mul]
  apply (abs_sub_le _ (DualMean.residual X ε) _).trans
  rw [abs_sub_comm (model ε X)]
  exact add_le_add (hv X hm ε h0 h1) (h he ε h0 h1)

theorem replace_tail {A ε : ℝ} (ha : 0 < A) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    (fun X : ℕ => Paper7Long.residual X ε) =o[evens] (fun X => (X:ℝ)) ↔
      cancellation A ε := by
  have hm : (fun X => model ε X - remainder A X ε) =o[evens] (fun X => (X:ℝ)) := by
    obtain ⟨K,hk,hK⟩ := model_error ha
    apply isLittleO_iff.mpr
    intro c hc
    rw [evens,Filter.eventually_inf_principal]
    filter_upwards [hK,absorb A,((tendsto_rpow_atTop ha).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop (K/c))] with X h hx hv
    intro he
    have hl : 0 < log X := by linarith [hx.2.1]
    have hu : K/c ≤ (log X)^A := hv
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast]
    apply (h he ε h0 h1).trans
    rw [scale,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hu) (Nat.cast_nonneg (α:=ℝ) X)]
  have ht : (fun X => Paper7Long.residual X ε - remainder A X ε) =o[evens] (fun X => (X:ℝ)) := by
    simpa only [Pi.add_apply,sub_add_sub_cancel] using (Paper7Point.negligible h0 h1).add hm
  constructor
  · intro he
    simpa only [cancellation,Pi.sub_apply,sub_sub_cancel] using he.sub ht
  intro he
  unfold cancellation at he
  simpa only [Pi.add_apply,sub_add_cancel] using ht.add he

theorem fixed {A ε b : ℝ} (ha : 0 < A) (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    Paper7PowerCut.expansion value ε b ↔ b = coeff ε ∧ cancellation A ε := by
  rw [← replace_tail ha h0 h1]; exact Paper7Rigidity.fixed h0 h1

theorem criterion {A δ : ℝ} (ha : 0 < A) (hd : δ ≤ 1/6) :
    cubicLaw value 4 δ ↔ ∀ ε : ℝ, 0 < ε → ε ≤ δ → cancellation A ε := by
  rw [Paper7Rigidity.criterion hd]
  exact forall_congr' fun _ => forall_congr' fun h0 =>
    forall_congr' fun h1 => replace_tail ha h0.le (h1.trans hd)

end

#print axioms compare
#print axioms model_error
#print axioms replace_tail
#print axioms fixed
#print axioms criterion
end GoldbachZfcReduction.ProductPoint
