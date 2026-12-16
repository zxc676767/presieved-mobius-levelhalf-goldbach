import RootCauchy
import SplitPoint
import TriMainTerm

set_option autoImplicit false
namespace GoldbachZfcReduction.RootCriterion
noncomputable section
open Finset Real Filter Asymptotics RootMaxCorr RootCauchy
open CollarPower SplitScale SplitPoint TriMainTerm Paper7Series Paper7PowerCut Paper7Point
open RoughLevels ProductPoint
open scoped Classical

def corrSum (X Y Z R D : ℕ) : ℝ :=
  ∑ q ∈ coprimeCap X D ⌈(log X) ^ 4⌉₊, maxCorr X Y Z R q

def unifCorrSum (X Y₀ Z R D : ℕ) : ℝ :=
  ∑ q ∈ coprimeCap X D ⌈(log X) ^ 4⌉₊, unifMaxCorr X Y₀ Z R q

theorem longSum_of_sequence {y : ℕ → ℕ}
    (h : (fun X : ℕ => (log X) ^ 5 * corrSum X (y X) (pivot X) (edge X) (limit X 1))
      =o[evens] (fun X : ℕ => (X : ℝ))) :
    (fun X : ℕ => SplitLines.sum X (y X) (pivot X) (edge X) (limit X 1))
      =o[evens] (fun X : ℕ => (X : ℝ)) := by
  apply isLittleO_iff.mpr
  intro c hc
  have hc32 : 0 < (c / 32) ^ 2 := by positivity
  have hev := h.def hc32
  rw [evens, Filter.eventually_inf_principal] at hev ⊢
  have hlog_ge := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (max (1 : ℝ) (16 / c)))
  filter_upwards [hev, hlog_ge] with X hX hl he
  have hl1 : 1 ≤ log X := (le_max_left _ _).trans hl
  have hlc : 16 / c ≤ log X := (le_max_right _ _).trans hl
  have hl0 : 0 < log X := zero_lt_one.trans_le hl1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast] at hX ⊢
  have hab := splitLines_cauchy he hl1 (y X) (pivot X) (edge X) (limit X 1)
  dsimp only at hab
  have ht1 : 8 * (X : ℝ) / log X ≤ (c / 2) * (X : ℝ) := by
    rw [div_le_iff₀ hl0]
    have hm := (div_le_iff₀ hc).mp hlc
    have hmul := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) X)
    linarith
  have hS_nn : 0 ≤ corrSum X (y X) (pivot X) (edge X) (limit X 1) :=
    sum_nonneg fun q _ => maxCorr_nonneg X _ _ _ q
  have hprod_nn : 0 ≤ (log X) ^ 5 * corrSum X (y X) (pivot X) (edge X) (limit X 1) :=
    mul_nonneg (by positivity) hS_nn
  have hX_bound : (log X) ^ 5 * corrSum X (y X) (pivot X) (edge X) (limit X 1) ≤
      (c / 32) ^ 2 * (X : ℝ) := by
    have h1 := hX he
    rwa [abs_of_nonneg hprod_nn] at h1
  have ht2 : 16 * √((X : ℝ) * (log X) ^ 5 * corrSum X (y X) (pivot X) (edge X) (limit X 1)) ≤
      (c / 2) * (X : ℝ) := by
    have hrad : (X : ℝ) * (log X) ^ 5 * corrSum X (y X) (pivot X) (edge X) (limit X 1) ≤
        ((c / 32) * (X : ℝ)) ^ 2 := by
      calc (X : ℝ) * (log X) ^ 5 * corrSum X (y X) (pivot X) (edge X) (limit X 1)
          = (X : ℝ) * ((log X) ^ 5 * corrSum X (y X) (pivot X) (edge X) (limit X 1)) := by ring
        _ ≤ (X : ℝ) * ((c / 32) ^ 2 * (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hX_bound (Nat.cast_nonneg X)
        _ = ((c / 32) * (X : ℝ)) ^ 2 := by ring
    calc 16 * √((X : ℝ) * (log X) ^ 5 * corrSum X (y X) (pivot X) (edge X) (limit X 1))
        ≤ 16 * √(((c / 32) * (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num)
      _ = 16 * ((c / 32) * (X : ℝ)) := by
          rw [Real.sqrt_sq (by positivity)]
      _ = (c / 2) * (X : ℝ) := by ring
  unfold corrSum at ht2
  linarith only [hab, ht1, ht2]

theorem cubic_from_corrSum {δ : ℝ} (hd : δ ≤ 1 / 6)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (fun X : ℕ => (log X) ^ 5 * corrSum X (cut X ε) (pivot X) (edge X) (limit X 1))
        =o[evens] (fun X : ℕ => (X : ℝ))) :
    Paper7PowerMain.cubicLaw CollarPower.value 4 δ := by
  rw [SplitPoint.criterion hd]
  intro ε h0 h1
  exact longSum_of_sequence (h ε h0 h1)

theorem cut_le_self {X : ℕ} (hx : 1 ≤ X) {ε : ℝ} (h0 : 0 ≤ ε) :
    cut X ε ≤ X := by
  unfold cut SquareScales.root
  have h1 : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hpow : (X : ℝ) ^ (1 / 2 - ε) ≤ (X : ℝ) := by
    calc (X : ℝ) ^ (1 / 2 - ε) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = (X : ℝ) := Real.rpow_one _
  exact (Nat.floor_mono hpow).trans (by simp)

theorem moving_from_unifCorrSum {δ : ℝ} (hd : δ ≤ 1 / 6)
    (h : (fun X : ℕ => (log X) ^ 5 * unifCorrSum X (cut X δ) (pivot X) (edge X) (limit X 1))
      =o[evens] (fun X : ℕ => (X : ℝ)))
    {u : ℕ → ℝ} (hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ δ) :
    (fun X : ℕ => TriMainTerm.residual X (u X)) =o[evens] (fun X : ℕ => (X : ℝ)) := by
  have hv : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ 1 / 6 :=
    hu.mono fun _ hx => ⟨hx.1, hx.2.trans hd⟩
  have hcorr : (fun X : ℕ =>
      (log X) ^ 5 * corrSum X (cut X (u X)) (pivot X) (edge X) (limit X 1))
      =o[evens] (fun X : ℕ => (X : ℝ)) := by
    apply isLittleO_iff.mpr
    intro c hc
    have hev := h.def hc
    rw [evens, Filter.eventually_inf_principal] at hev ⊢
    filter_upwards [hev, hu, UniformTransfer.absorb 1] with X hX huX h1 he
    have hx1 : 1 ≤ X := by linarith [h1.1]
    have hlog_nn : 0 ≤ (log X) ^ 5 := by
      have : 0 ≤ log X := by linarith [h1.2.1]
      positivity
    have hlo : cut X δ ≤ cut X (u X) := SplitPoint.decreasing hx1 huX.2
    have hhi : cut X (u X) ≤ X := cut_le_self hx1 huX.1
    have hsum_le : corrSum X (cut X (u X)) (pivot X) (edge X) (limit X 1) ≤
        unifCorrSum X (cut X δ) (pivot X) (edge X) (limit X 1) :=
      sum_le_sum fun q _ => maxCorr_le_unifMaxCorr hlo hhi
    have hnn1 : 0 ≤ (log X) ^ 5 * corrSum X (cut X (u X)) (pivot X) (edge X) (limit X 1) :=
      mul_nonneg hlog_nn (sum_nonneg fun q _ => maxCorr_nonneg X _ _ _ q)
    have hnn2 : 0 ≤ (log X) ^ 5 * unifCorrSum X (cut X δ) (pivot X) (edge X) (limit X 1) :=
      mul_nonneg hlog_nn (sum_nonneg fun q _ => unifMaxCorr_nonneg X _ _ _ q)
    have hbig := hX he
    rw [Real.norm_eq_abs, abs_of_nonneg hnn2] at hbig
    rw [Real.norm_eq_abs, abs_of_nonneg hnn1]
    exact (mul_le_mul_of_nonneg_left hsum_le hlog_nn).trans hbig
  have hlong : (fun X : ℕ => SplitPoint.longSum X (u X)) =o[evens] (fun X : ℕ => (X : ℝ)) :=
    longSum_of_sequence hcorr
  have hrem := (SplitPoint.moving hv).mpr hlong
  simpa only [Pi.add_apply, sub_add_cancel] using (TriMainTerm.error hv).add hrem

theorem uniform_from_unifCorrSum {δ : ℝ} (hd : δ ≤ 1 / 6)
    (h : (fun X : ℕ => (log X) ^ 5 * unifCorrSum X (cut X δ) (pivot X) (edge X) (limit X 1))
      =o[evens] (fun X : ℕ => (X : ℝ)))
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in evens, ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
      |CollarPower.value X ε - coeff ε * singular X * X| ≤ c * X := by
  by_cases hd' : 0 ≤ δ
  · let P (X : ℕ) (ε : ℝ) := 0 ≤ ε ∧ ε ≤ δ ∧ c * X < |TriMainTerm.residual X ε|
    let u (X : ℕ) := if he : ∃ ε, P X ε then Classical.choose he else 0
    have hs (X : ℕ) (he : ∃ ε, P X ε) : P X (u X) := by
      rw [show u X = Classical.choose he from dif_pos he]
      exact Classical.choose_spec he
    have hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ δ := by
      apply Eventually.of_forall
      intro X
      by_cases he : ∃ ε, P X ε
      · exact ⟨(hs X he).1, (hs X he).2.1⟩
      simp [u, he, hd']
    filter_upwards [(moving_from_unifCorrSum hd h hu).def hc] with X hX
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast] at hX
    intro ε h0 hε
    apply le_of_not_gt
    intro he
    exact (hs X ⟨ε, h0, hε, he⟩).2.2.not_le hX
  exact Eventually.of_forall fun _ _ h0 hε => False.elim (hd' (h0.trans hε))

end

#print axioms longSum_of_sequence
#print axioms cubic_from_corrSum
#print axioms cut_le_self
#print axioms moving_from_unifCorrSum
#print axioms uniform_from_unifCorrSum
end GoldbachZfcReduction.RootCriterion
