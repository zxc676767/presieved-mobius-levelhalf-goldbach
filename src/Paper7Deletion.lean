import ClassLower

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Deletion
noncomputable section
open Finset Filter PairRectangle PairGrowth Paper7Cut UniformTransfer DeletionObstruction

theorem identify (w a N : ℕ) :
    ClassCost.subtotal (a:ZMod w) N = ProgressionBridge.prefixSum a w N := by
  classical
  rw [ClassCost.subtotal,ProgressionBridge.prefixSum,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  simp only [ArithmeticFunction.vonMangoldt.residueClass,Set.indicator,Set.mem_setOf_eq,
    ZMod.natCast_eq_natCast_iff]

theorem classes (w : ℕ) (hw : 2 ≤ w) :
    ∀ᶠ N : ℕ in atTop, ∀ a ∈ units w, (N:ℝ)/(7776*w.totient) ≤ mass w a N := by
  haveI : NeZero w := ⟨by omega⟩
  refine (eventually_all_finset _).mpr fun a ha => ?_
  obtain ⟨hr,hc⟩ := mem_filter.mp ha
  have hlt := mem_range.mp hr
  have hp := ClassLower.progression (a:ZMod w) ((ZMod.isUnit_iff_coprime _ _).mpr hc.symm)
  have ht : (0:ℝ) < w.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < w)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (7776*(w.totient:ℝ)))
  filter_upwards [hlog,hp,absorb 1,SquareScales.margin (1+1) 1 (by norm_num)]
    with N hg h1 hv hm
  obtain ⟨h9,hl,_⟩ := hv
  change 7776*(w.totient:ℝ) ≤ Real.log N at hg
  rw [identify] at h1
  have h2 := FixedClasses.discard (by omega : 1 ≤ N) (Nat.mod_eq_of_lt hlt)
  have h3 := PrefixPNT.log_error (by omega : 3 ≤ N) hl hm
  have h4 : scale N 1 ≤ (N:ℝ)/(7776*w.totient) := by
    rw [scale,Real.rpow_one]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hg
  have h5 : (N:ℝ)/(3888*w.totient) = 2*((N:ℝ)/(7776*w.totient)) := by field_simp; ring
  linarith only [h1,h2,h3,h4,h5]

theorem below {w N : ℕ} (hw : 2 ≤ w)
    (h : ∀ a ∈ units w, (N:ℝ)/(7776*w.totient) ≤ mass w a N) :
    (N:ℝ)^2/(60466176*w.totient) ≤ ∑ s ∈ targets w N, R s := by
  have ht : (0:ℝ) < w.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < w)
  apply le_trans _ regroup
  calc
    _ = ∑ _a ∈ units w, ((N:ℝ)/(7776*w.totient))*((N:ℝ)/(7776*w.totient)) := by
      rw [sum_const,nsmul_eq_mul,show (units w).card = w.totient by rfl]
      field_simp
      ring
    _ ≤ _ := sum_le_sum fun a ha => mul_le_mul (h a ha) (h _ (opposite hw ha))
      (by positivity) ((by positivity : 0 ≤ (N:ℝ)/(7776*w.totient)).trans (h a ha))

theorem no_linear : ¬ Linear := by
  rintro ⟨C,hc,hu⟩
  obtain ⟨w,hw,_,hg⟩ := OddModuli.unbounded (241864704*C)
  obtain ⟨N,hl,hn⟩ := ((classes w hw).and (eventually_ge_atTop 1)).exists
  have hw' : 0 < w := by omega
  have ht : (0:ℝ) < w.totient := by exact_mod_cast Nat.totient_pos.mpr hw'
  have hx : (0:ℝ) < N := by exact_mod_cast hn
  have hv := (below hw hl).trans (above hw' hc hu)
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hv
  linarith only [hv,mul_lt_mul_of_pos_right hg (sq_pos_of_pos hx)]


theorem no_lower : ¬ Lower := by
  obtain ⟨B,hb,hB⟩ := PsiFromMobius.quantitative 1 (by norm_num)
  exact fun h => no_linear
    (forces hb (hB.mono (fun _ hv => (abs_le.mp hv).2)) h)

theorem conflict : ¬ Printed := by
  rintro ⟨C,hc,hC⟩
  apply no_lower
  refine ⟨C,hc,?_⟩
  filter_upwards [hC] with X h
  intro he
  linarith only [(abs_le.mp (h he)).1]

theorem failures (C : ℝ) (hc : 0 ≤ C) (N : ℕ) :
    ∃ X ≥ N, Even X ∧ kept X < (X:ℝ) - C*scale X 1 := by
  by_contra! h
  exact no_lower ⟨C,hc,eventually_atTop.mpr ⟨N,h⟩⟩

theorem audit : Paper7MassRepair.Corrected ∧ ¬ Printed ∧
    (∀ C : ℝ, 0 ≤ C → ∀ N : ℕ, ∃ X ≥ N, Even X ∧ kept X < (X:ℝ)-C*scale X 1) :=
  ⟨PsiFromMobius.deletion,conflict,failures⟩

end

#print axioms identify
#print axioms classes
#print axioms below
#print axioms no_linear
#print axioms no_lower
#print axioms conflict
#print axioms failures
#print axioms audit
end GoldbachZfcReduction.Paper7Deletion
