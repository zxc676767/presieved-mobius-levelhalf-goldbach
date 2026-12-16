import ReverseCriterion

set_option autoImplicit false
namespace GoldbachZfcReduction.ReverseVolume
noncomputable section
open Finset Real Filter ReverseScalar ReverseCriterion ReverseRange ReversePoint Paper7Point PowerLengths
open SplitScale SplitGap RoughLevels CollarPower Paper7PrimeRows Asymptotics
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

variable {X Y Z R p m : ℕ}

theorem item (hp : p ∈ outer X Y Z) (hm : m ∈ Ioc (lower Y Z R p) (upper X R p)) :
    1 ≤ log p * ReverseRange.slope p m ∧ log p * ReverseRange.slope p m ≤ 2 := by
  obtain ⟨h1,h2,h3,_⟩ := prime hp
  have hv := ((membership h1.pos h3).mp hm).2.2.2
  have hl := log_pos (by exact_mod_cast h1.one_lt : (1:ℝ) < p)
  have hu := log_le_log (by exact_mod_cast h1.pos) (Nat.cast_le.mpr (h3.trans hv.le))
  have ht : 0 < log m := hl.trans_le hu
  rw [ReverseRange.slope,mul_add,mul_inv_cancel₀ hl.ne',← div_eq_mul_inv]
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith [(div_le_one ht).mpr hu]⟩

theorem row (hp : p ∈ outer X Y Z) (R : ℕ) :
    0 ≤ log p * ReverseFlat.mass X Y Z R p ∧
    log p * ReverseFlat.mass X Y Z R p ≤ 2*stop X p := by
  rw [ReverseFlat.mass,mul_sum]
  refine ⟨sum_nonneg (fun _ hm => zero_le_one.trans (item hp hm).1),?_⟩
  apply (sum_le_sum (fun m hm => (item hp hm).2)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,mul_comm]
  have he : upper X R p ≤ stop X p := min_le_left _ _
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((Nat.sub_le _ _).trans he)) (by norm_num)

theorem bound (hb : PowerReciprocal.sumInv X Y ≤ 56) (Z R : ℕ) :
    0 ≤ volume X Y Z R ∧ volume X Y Z R ≤ 112*X := by
  unfold volume
  refine ⟨sum_nonneg (fun p hp => (row hp R).1),?_⟩
  have hsub : (outer X Y Z).filter (fun p => Y < stop X p) ⊆ active X Y := by
    intro p h
    obtain ⟨hp,hm⟩ := mem_filter.mp h
    obtain ⟨h1,h2,_⟩ := prime hp
    have hd : p ≤ (X-2)/(Y+1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by
        rw [mul_comm];exact (Nat.le_div_iff_mul_le h1.pos).mp hm)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h2,hd⟩,(mem_filter.mp hp).2.1⟩
  rw [← sum_subset (f:=fun p : ℕ => log p * ReverseFlat.mass X Y Z R p) (filter_subset (fun p => Y < stop X p) (outer X Y Z)) (by
    intro p hp hn
    have ht : stop X p ≤ Y := le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hp,h⟩))
    have he : upper X R p ≤ lower Y Z R p :=
      (show upper X R p ≤ stop X p from min_le_left _ _).trans (ht.trans ((le_max_left Y Z).trans (le_max_left _ _)))
    change log p * ReverseFlat.mass X Y Z R p = 0
    rw [ReverseFlat.mass,Ioc_eq_empty_of_le he,sum_empty,mul_zero])]
  apply (sum_le_sum (fun p hp => (row (mem_filter.mp hp).1 R).2)).trans
  rw [← mul_sum]
  have ht := (sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => Nat.cast_nonneg (α:=ℝ) (stop X p))).trans (RoughLength.total hb)
  linarith only [ht]

theorem reduce {δ : ℝ} (hd : δ ≤ 1/6)
    (hc : Tendsto correction evens (nhds 0)) :
    Paper7PowerMain.cubicLaw value 4 δ ↔ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (fun X => twin X (cut X ε) (pivot X) (edge X) (limit X 1) (K X))
        =o[evens] (fun X => (X:ℝ)) := by
  rw [ReverseCriterion.criterion hd]
  refine forall_congr' fun ε => forall_congr' fun h0 => forall_congr' fun h1 => ?_
  have hv : (fun X => volume X (cut X ε) (pivot X) (edge X)*correction X)
      =o[evens] (fun X => (X:ℝ)) := by
    apply isLittleO_iff.mpr
    intro c hc'
    have ht := (Metric.tendsto_nhds.mp hc) (c/112) (by positivity)
    have hh : ∀ᶠ X in evens, PowerReciprocal.sumInv X (cut X ε) ≤ 56 := by
      rw [evens,Filter.eventually_inf_principal]
      filter_upwards [PowerReciprocal.bounded] with X h
      exact fun _ => h ε h0.le (h1.trans hd)
    filter_upwards [ht,hh] with X h hb
    rw [Real.dist_eq,sub_zero] at h
    have hr := bound hb (pivot X) (edge X)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast,abs_mul,abs_of_nonneg hr.1]
    exact (mul_le_mul hr.2 h.le (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  unfold resolved residue
  unfold correction at hv
  constructor
  · intro h
    simpa only [Pi.sub_apply,add_sub_cancel_right] using h.sub hv
  intro h
  exact h.add hv

end

#print axioms item
#print axioms row
#print axioms bound
#print axioms reduce
end GoldbachZfcReduction.ReverseVolume
