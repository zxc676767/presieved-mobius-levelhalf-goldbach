import Paper7Collar
import CollarPower
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7PowerCut
noncomputable section
open Filter Finset Real Paper7Series Paper7Collar CollarPower Asymptotics

theorem strictly {A : ℝ} (ha : 0 < A) {X : ℕ} (hx : 4 ≤ X) : 0 < majorant X A := by
  have h4 : (4:ℝ) ≤ X := by exact_mod_cast hx
  have hl : 1 < log X := (lt_log_iff_exp_lt (by linarith : (0:ℝ) < X)).mpr
    (by linarith [exp_one_lt_d9])
  have hp : 0 < log X := by linarith
  have hq := log_pos hl
  have hs : 0 < singular X := by linarith [Paper7Series.positive X]
  have h0 : (0:ℝ) < X := by linarith
  unfold majorant
  positivity

theorem all_X {A : ℝ} (ha : 0 < A) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 4 ≤ X →
      0 ≤ contribution X A ∧ contribution X A ≤ D*majorant X A := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Paper7Collar.upper ha)
  have hs : ∀ᶠ D : ℝ in atTop, ∀ X ∈ range N, 4 ≤ X → contribution X A ≤ D*majorant X A := by
    refine (eventually_all_finset _).mpr fun X _ => ?_
    filter_upwards [eventually_ge_atTop (contribution X A / majorant X A)] with D h
    intro hx
    exact (div_le_iff₀ (strictly ha hx)).mp h
  obtain ⟨D,hD,h1,h2⟩ := (hs.and ((eventually_gt_atTop 0).and (eventually_ge_atTop constant))).exists
  refine ⟨D,h1,fun X hx => ⟨Paper7Balanced.nonneg _ _,?_⟩⟩
  rcases lt_or_ge X N with hh|hh
  · exact hD X (mem_range.mpr hh) hx
  exact (hN X hh).2.trans (mul_le_mul_of_nonneg_right h2 (strictly ha hx).le)

def coeff (ε : ℝ) := log ((1+2*ε)/(1-2*ε))

theorem cubic {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    |coeff ε - 4*ε| ≤ 24*ε^3 := by
  have h2 : 0 ≤ 2*ε := by linarith
  have h3 : |2*ε| < 1 := by rw [abs_of_nonneg h2]; linarith
  have h4 : |-(2*ε)| < 1 := by rwa [abs_neg]
  have h5 := abs_log_sub_add_sum_range_le h3 2
  have h6 := abs_log_sub_add_sum_range_le h4 2
  rw [abs_neg] at h6
  have hm : |2*ε|^(2+1) / (1-|2*ε|) ≤ 12*ε^3 := by
    rw [div_le_iff₀ (by linarith),abs_of_nonneg h2]
    change (2*ε)^3 ≤ 12*ε^3*(1-2*ε)
    linarith only [mul_nonneg (show 0 ≤ ε^3 by positivity) (show 0 ≤ 1-6*ε by linarith)]
  have hh := abs_le.mp (h5.trans hm)
  have ht := abs_le.mp (h6.trans hm)
  norm_num [sum_range_succ,sub_neg_eq_add] at hh ht
  rw [coeff,log_div (by linarith) (by linarith),abs_le]
  constructor <;> linarith only [hh.1,hh.2,ht.1,ht.2]

theorem gap {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    (fun X : ℕ => value X ε - total X ε) =o[atTop] (fun X : ℕ => (X:ℝ)) := by
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [approximation 1,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2/c))] with X h hl
  obtain ⟨hn,hu⟩ := h ε h0 h1
  have hp : 2/c ≤ log X := hl
  have hv : 0 < log X := (by positivity : 0 < 2/c).trans_le hp
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hn,abs_of_nonneg (Nat.cast_nonneg X)]
  apply hu.trans
  rw [UniformTransfer.scale,rpow_one,← mul_div_assoc,div_le_iff₀ hv]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hp) (Nat.cast_nonneg (α:=ℝ) X)]

def expansion (f : ℕ → ℝ → ℝ) (ε b : ℝ) :=
  (fun X : ℕ => f X ε - b*singular X*X) =o[atTop ⊓ Filter.principal {n : ℕ | Even n}] (fun X : ℕ => (X:ℝ))

theorem criterion {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) (b : ℝ) :
    expansion value ε b ↔ expansion total ε b := by
  have hg : (fun X : ℕ => value X ε - total X ε) =o[atTop ⊓ Filter.principal {n : ℕ | Even n}] (fun X : ℕ => (X:ℝ)) := (gap h0 h1).mono inf_le_left
  unfold expansion
  constructor
  · intro h
    simpa only [Pi.sub_apply,sub_sub_sub_cancel_left] using h.sub hg
  · intro h
    simpa only [Pi.add_apply,sub_add_sub_cancel] using hg.add h

theorem transfer {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) (h : expansion total ε (coeff ε)) :
    ∃ b : ℝ, |b-4*ε| ≤ 24*ε^3 ∧ expansion value ε b :=
  ⟨coeff ε,cubic h0 h1,(criterion h0 h1 _).mpr h⟩

end

#print axioms strictly
#print axioms all_X
#print axioms cubic
#print axioms gap
#print axioms criterion
#print axioms transfer
end GoldbachZfcReduction.Paper7PowerCut
