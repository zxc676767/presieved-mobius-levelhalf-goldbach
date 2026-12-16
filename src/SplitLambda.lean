import SplitTransfer
import SplitPoint

set_option autoImplicit false
namespace GoldbachZfcReduction.SplitLambda
noncomputable section
open Filter Finset Real UniformTransfer PowerLengths Paper7PrimeRows
open SplitScale SplitWeights SplitLines RoughThin RoughLevels WeightedPan
open CollarPower Asymptotics Paper7Point SplitPoint
open scoped Classical

def amplitude (X Z R p m : ℕ) : ℝ :=
  if keep X Z R p m then (log p)⁻¹ + (log m)⁻¹ else 0

def response (X : ℕ) (ε : ℝ) :=
  full X (cut X ε) (limit X 1) (amplitude X (pivot X) (edge X))

variable {X Y Z R p m : ℕ}

theorem adjust (hp : good X p) (hm : good X m) (Z R : ℕ) :
    amplitude X Z R p m * (prime X p*prime X m) = test X Z R p m := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.1.one_lt
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm.1.one_lt
  have hl := log_pos hp'
  have hr := log_pos hm'
  rw [prime,prime,if_pos hp,if_pos hm,amplitude,SplitLines.test,Nat.cast_mul,log_mul (by linarith : (p:ℝ) ≠ 0) (by linarith : (m:ℝ) ≠ 0)]
  split
  · rw [add_mul,inv_mul_cancel_left₀ hl.ne',mul_left_comm,inv_mul_cancel₀ hr.ne',mul_one,add_comm]
  simp

theorem exact_range (X Y Z R D : ℕ) :
    primeForm X Y D (amplitude X Z R) = SplitRows.mixed X Y Z R D := by
  have hs : active X Y ⊆ Ioc Y X := by
    intro p hp
    exact mem_Ioc.mpr ⟨(bounds hp).1,(ProductRows.extent hp).2.1⟩
  rw [toRows,primeForm,bilinear]
  symm
  refine Eq.trans ?_ (sum_subset hs ?_)
  · refine sum_congr rfl fun p hp => ?_
    have hg : good X p := (mem_filter.mp hp).2
    rw [ProductRows.slice,sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : good X m
    · rw [if_pos hm,mul_assoc,adjust hg hm]
    simp [hm,prime]
  intro p hp hn
  refine sum_eq_zero fun m hm => ?_
  have hv : p*m ≤ X-2 := (mem_filter.mp ((interval p X Y hp) ▸ hm :
    m ∈ (Ioc Y X).filter fun m => p*m ≤ X-2)).2
  have hq : ¬ good X p := by
    intro hh
    have hu : p ≤ dual X Y := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
      ((Nat.mul_le_mul_left p (mem_Ioc.mp hm).1).trans hv)
    exact hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1,hu⟩,hh⟩)
  simp [prime,hq]

theorem bound (hy : 1 ≤ log Y) (hp : p ∈ Ioc Y X) (hm : m ∈ Ioc Y (stop X p)) :
    |amplitude X Z R p m| ≤ 2 := by
  have hY : 0 < Y := by
    by_contra! h
    norm_num [Nat.eq_zero_of_le_zero h] at hy
  have hv (q : ℕ) (hq : Y < q) : |(log q)⁻¹| ≤ 1 := by
    have hh := hy.trans (log_le_log (by positivity) (Nat.cast_le.mpr hq.le))
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ hh
  unfold amplitude
  split
  · exact (abs_add_le _ _).trans ((add_le_add (hv _ (mem_Ioc.mp hp).1)
      (hv _ (mem_Ioc.mp hm).1)).trans (by norm_num))
  norm_num

theorem comparison (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |response X ε - longSum X ε| ≤ C*scale X A := by
  obtain ⟨C,hc,hC⟩ := SplitTransfer.uniform A
  refine ⟨C,hc,?_⟩
  filter_upwards [hC,PowerWindow.window] with X h hw
  intro he ε h0 h1
  have hg := (hw ε h0 h1).1
  have hy : 1 ≤ log (cut X ε) := by linarith [hg.big,hg.wide]
  rw [response,longSum,SplitLines.identity he,← exact_range]
  exact h ε h0 h1 _ _ (fun _ hp _ hm => bound hy hp hm)

theorem moving {u : ℕ → ℝ} (hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ 1/6) :
    (fun X => ProductPoint.remainder 1 X (u X) - response X (u X))
      =o[evens] (fun X => (X:ℝ)) := by
  obtain ⟨C,hc,hC⟩ := comparison 1
  have he : (fun X => response X (u X) - longSum X (u X)) =o[evens] (fun X => (X:ℝ)) := by
    apply isLittleO_iff.mpr
    intro c hc'
    rw [evens,Filter.eventually_inf_principal]
    filter_upwards [hC,hu,absorb 1,
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (C/c))] with X h ha ht hl
    intro hx
    have hp : 0 < log X := by linarith [ht.2.1]
    have hl' : C/c ≤ log X := hl
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast]
    apply (h hx _ ha.1 ha.2).trans
    rw [scale,rpow_one,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc').mp hl') (Nat.cast_nonneg (α:=ℝ) X)]
  simpa only [Pi.sub_apply,sub_sub_sub_cancel_right] using (SplitPoint.negligible hu).sub he

theorem criterion {δ : ℝ} (hd : δ ≤ 1/6) :
    Paper7PowerMain.cubicLaw value 4 δ ↔ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (fun X => response X ε) =o[evens] (fun X => (X:ℝ)) := by
  rw [ProductPoint.criterion (by norm_num : (0:ℝ) < 1) hd]
  refine forall_congr' fun ε => forall_congr' fun h0 => forall_congr' fun h1 => ?_
  have hv := moving (u:=fun _ => ε) (Eventually.of_forall fun _ => ⟨h0.le,h1.trans hd⟩)
  unfold ProductPoint.cancellation
  constructor
  · intro h
    simpa only [Pi.sub_apply,sub_sub_cancel] using h.sub hv
  intro h
  simpa only [Pi.add_apply,sub_add_cancel] using hv.add h

end

#print axioms adjust
#print axioms exact_range
#print axioms bound
#print axioms comparison
#print axioms moving
#print axioms criterion
end GoldbachZfcReduction.SplitLambda
