import DualDensity

set_option autoImplicit false
namespace GoldbachZfcReduction.DualBracket
noncomputable section
open Filter Finset Real DualCounting DualMain DualDensity
open CollarPower (value)
open Paper7Series (singular)
open Paper7PowerCut

def lower (T : ℕ) (ε r : ℝ) := (block T).filter fun X =>
  (coeff ε-r)*singular X*X ≤ value X ε
def upper (T : ℕ) (ε r : ℝ) := (block T).filter fun X =>
  value X ε ≤ (coeff ε+r)*singular X*X

theorem bracket {c : ℝ} (hc : 0 < c) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ᶠ T : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ η : ℝ, 0 < η → ε ≤ η → D ≤ η*log T →
        δ*T ≤ (lower T ε (c*η)).card ∧ δ*T ≤ (upper T ε (c*η)).card := by
  obtain ⟨D,hd,hD⟩ := DualDensity.uniform hc
  have hj := DualSquare.pos
  have hk := DualDensity.pos
  refine ⟨fraction c K,D,by unfold fraction; positivity,hd,?_⟩
  filter_upwards [hD] with T h
  intro ε h0 h1 η hη he ht
  have ha : hits T ε η c 1 = lower T ε (c*η) := by
    ext X
    simp only [hits,lower,mem_filter,le_div_iff₀ hη,one_mul,error]
    exact and_congr_right fun _ => by constructor <;> intro <;> linarith
  have hb : hits T ε η c (-1) = upper T ε (c*η) := by
    ext X
    simp only [hits,upper,mem_filter,le_div_iff₀ hη,neg_one_mul,error]
    exact and_congr_right fun _ => by constructor <;> intro <;> linarith
  rw [← ha,← hb]
  exact ⟨h ε h0 h1 η hη he ht 1 (by norm_num),h ε h0 h1 η hη he ht (-1) (by norm_num)⟩

theorem relative {c : ℝ} (hc : 0 < c) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ᶠ T : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ 1/6 →
      D ≤ ε*log T →
        δ*T ≤ (lower T ε (c*ε)).card ∧ δ*T ≤ (upper T ε (c*ε)).card := by
  obtain ⟨δ,D,hδ,hd,hD⟩ := bracket hc
  refine ⟨δ,D,hδ,hd,?_⟩
  filter_upwards [hD] with T h
  exact fun ε h0 he ht => h ε h0.le he ε h0 le_rfl ht

theorem samples {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      (lower T ε c).Nonempty ∧ (upper T ε c).Nonempty := by
  obtain ⟨δ,D,hδ,_,hD⟩ := bracket hc
  filter_upwards [hD,eventually_ge_atTop 1,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop D)] with T h ht hl
  intro ε h0 h1
  have hv := h ε h0 h1 1 (by norm_num) (by linarith) (by rw [one_mul]; exact hl)
  rw [mul_one] at hv
  have hp : 0 < δ*T := by positivity
  have hL := hp.trans_le hv.1
  have hU := hp.trans_le hv.2
  exact ⟨card_pos.mp (by exact_mod_cast hL),card_pos.mp (by exact_mod_cast hU)⟩

end

#print axioms bracket
#print axioms relative
#print axioms samples
end GoldbachZfcReduction.DualBracket
