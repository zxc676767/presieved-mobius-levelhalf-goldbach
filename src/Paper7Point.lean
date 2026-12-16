import PointGraph
import Paper7Rigidity

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Point
noncomputable section
open Filter Finset Real Asymptotics DualCounting UniformTransfer ShiftBridge
open Paper7PowerCut Paper7PowerMain PointGraph
open CollarPower (value)

def evens : Filter ℕ := atTop ⊓ Filter.principal {n : ℕ | Even n}
def far (ε : ℝ) (X : ℕ) := remainder X (width X 1) ε
def model (ε : ℝ) (X : ℕ) := bare X ε X
def upper (ε : ℝ) := ∀ c : ℝ, 0 < c → ∀ᶠ X : ℕ in evens, far ε X ≤ c*(X:ℝ)^2

variable {ε : ℝ}

theorem negligible (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    (fun X : ℕ => Paper7Long.residual X ε - model ε X) =o[evens] (fun X => (X:ℝ)) := by
  obtain ⟨C,hc,hC⟩ := pointwise (A:=1) (by norm_num)
  obtain ⟨D,hd,hD⟩ := original (A:=1) (by norm_num)
  apply isLittleO_iff.mpr
  intro c hc'
  rw [evens,Filter.eventually_inf_principal]
  filter_upwards [hC,hD,RoughTotal.canonical (A:=1) (by norm_num),absorb 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop ((D+C)/c))] with X h h' hu ht hh
  intro he
  have hx : X ∈ block X := mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨by unfold half; have := ht.1; omega,le_rfl⟩,he⟩
  have hv : |DualMean.residual X ε - Paper7Long.residual X ε| ≤ D*scale X 1 :=
    h' X hx ε h0 h1 _ (hu ε h0 h1)
  have hl : 0 < log X := by linarith [ht.2.1]
  have hh' : (D+C)/c ≤ log X := hh
  rw [abs_sub_comm] at hv
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast,model]
  apply (abs_sub_le _ _ _).trans ((add_le_add hv (h X hx ε h0 h1)).trans _)
  rw [← add_mul,scale,rpow_one,← mul_div_assoc,div_le_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc').mp hh') (Nat.cast_nonneg (α:=ℝ) X)]

theorem discard (ε : ℝ) :
    (fun X => (model ε X)^2 - far ε X) =o[evens] (fun X => (X:ℝ)^2) := by
  apply isLittleO_iff.mpr
  intro c hc
  apply Eventually.filter_mono (show evens ≤ (atTop : Filter ℕ) from inf_le_left)
  filter_upwards [PointGraph.small 1,absorb 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (256/c))] with X h ht hh
  have hv : 256/c ≤ log X := hh
  have hl : 0 < log X := by linarith [ht.2.1]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (X:ℝ))]
  apply ((difference X (width X 1) ε).trans (h ε)).trans
  rw [rpow_one,div_le_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hv) (sq_nonneg (X:ℝ))]

theorem test (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    (fun X => Paper7Long.residual X ε) =o[evens] (fun X => (X:ℝ)) ↔ upper ε := by
  have h := negligible h0 h1
  constructor
  · intro hu c hc
    have hv : model ε =o[evens] (fun X => (X:ℝ)) := by
      simpa only [Pi.sub_apply,sub_sub_cancel] using hu.sub h
    have hh : far ε =o[evens] (fun X => (X:ℝ)^2) := by
      simpa only [Pi.sub_apply,Pi.pow_apply,sub_sub_cancel] using
        (hv.pow (by decide : 0 < (2:ℕ))).sub (discard ε)
    filter_upwards [hh.def hc] with X hx
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (X:ℝ))] at hx
    exact (le_abs_self _).trans hx
  intro hu
  have hv : model ε =o[evens] (fun X => (X:ℝ)) := by
    apply isLittleO_iff.mpr
    intro c hc
    filter_upwards [hu (c^2/2) (by positivity),(discard ε).def
      (by positivity : 0 < c^2/2)] with X h1 h2
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (X:ℝ))] at h2
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast]
    have hs : |model ε X|^2 ≤ (c*X)^2 := by
      rw [sq_abs]
      linarith only [h1,(abs_le.mp h2).2]
    exact le_of_sq_le_sq hs (by positivity)
  simpa only [Pi.add_apply,sub_add_cancel] using h.add hv

theorem fixed (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) (b : ℝ) :
    expansion value ε b ↔ b = coeff ε ∧ upper ε := by
  rw [Paper7Rigidity.fixed h0 h1,← test h0 h1]; rfl

theorem criterion {δ : ℝ} (hd : δ ≤ 1/6) :
    cubicLaw value 4 δ ↔ ∀ ε : ℝ, 0 < ε → ε ≤ δ → upper ε := by
  rw [Paper7Rigidity.criterion hd]
  exact forall_congr' fun _ => forall_congr' fun h0 =>
    forall_congr' fun h1 => test h0.le (h1.trans hd)

end

#print axioms negligible
#print axioms discard
#print axioms test
#print axioms fixed
#print axioms criterion
end GoldbachZfcReduction.Paper7Point
