import TwistThreshold

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Siegel
noncomputable section
open Filter DirichletCharacter TwistThreshold BVCharacter UniformTransfer

/-- The only characters to which the L-value estimate will be applied. -/
def Target {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  2 ≤ q ∧ _root_.Odd q ∧ Squarefree q ∧ IsPrimitive χ ∧ χ^2 = 1

/-- The constant may depend on ε. No effectiveness is asserted. -/
def Lower (ε : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ q : ℕ, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
    Target χ → D/(q:ℝ)^ε ≤ ‖LFunction χ 1‖

def Siegel : Prop := ∀ ε : ℝ, 0 < ε → Lower ε

theorem compare {c ε D : ℝ} (he : 0 < ε) (hd : 0 < D) (hc : c*ε < 1/44) :
    ∀ᶠ y : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ y^c →
      1/root y ≤ D/(q:ℝ)^ε := by
  have hr : 0 < 1/44-c*ε := by linarith
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop hr).eventually (eventually_ge_atTop (1/D))] with y hy hw
  intro q hq hq'
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg q) hq' he.le
  rw [← Real.rpow_mul hy.le] at hh
  change 1/D ≤ y^(1/44-c*ε) at hw
  rw [Real.rpow_sub hy,div_le_div_iff₀ hd (by positivity)] at hw
  rw [root,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh,hw]

theorem sufficient {b c ε : ℝ} (hb : 0 < b) (hc : 0 < c) (he : 0 < ε)
    (hs : c*ε < 1/44) (hl : Lower ε) : OddReverse.Control b c := by
  obtain ⟨D,hd,hD⟩ := hl
  apply (exceptional_iff hb hc).mpr
  refine ⟨0,le_rfl,?_⟩
  have hu := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hu.eventually (compare he hd hs)] with N hN
  intro q _ hq ho hf hu χ hp hs hbad
  exact False.elim (not_lt_of_ge ((hN q (by omega) hu).trans
    (hD q χ ⟨hq,ho,hf,hp,hs⟩)) hbad)

theorem control (hl : Siegel) : Paper7OddSW.Restricted := by
  intro b c hb hc
  have he : 0 < 1/(88*c) := by positivity
  have hs : c*(1/(88*c)) < 1/44 := by
    rw [show c*(1/(88*c)) = 1/88 by field_simp; ring]
    norm_num
  exact sufficient hb hc he hs (hl _ he)

theorem theorem11i (hl : Siegel) : Paper7OddSW.Both :=
  Paper7OddSW.both_iff.mpr (control hl)

theorem static_at {A ε : ℝ} (ha : 0 < A) (he : 0 < ε)
    (hs : MovingScale.index A * ε < 1/44) (hl : Lower ε) : OddReverse.Static A := by
  have hc : 0 < MovingScale.index A := by unfold MovingScale.index; linarith
  exact Paper7OddSW.suffices_at ha (sufficient (by linarith) hc he hs hl)

end

#print axioms compare
#print axioms sufficient
#print axioms control
#print axioms theorem11i
#print axioms static_at
end GoldbachZfcReduction.Paper7Siegel
