import Paper7Square

/- Summation by parts for both 1.1(i) endpoint means. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.WeightedMoment
noncomputable section
open Finset LogMoment

def weighted (f : ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ Icc 1 n, (d:ℝ)*(f d*Real.log d)

theorem layers (Y : ℕ) (f : ℕ → ℝ) :
    weighted f Y = ∑ k ∈ range Y, (moment f Y-moment f k) := by
  induction Y with
  | zero => simp [weighted]
  | succ Y ih =>
    have h : moment f (Y+1) = moment f Y + f (Y+1)*Real.log (↑(Y+1:ℕ):ℝ) := by
      rw [moment,sum_Icc_succ_top (Nat.succ_pos Y)]
      rfl
    rw [weighted,sum_Icc_succ_top (Nat.succ_pos Y),← weighted,ih,sum_range_succ,h,
      sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
    push_cast
    ring

theorem rough {f : ℕ → ℝ} {T X : ℕ} (ht : T ≤ X)
    (hf : ∀ d ∈ Icc 1 X, |f d| ≤ 1) :
    |moment f T| ≤ T * Real.log X := by
  unfold moment
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _d ∈ Icc 1 T, Real.log X)
  · refine sum_le_sum fun d hd => ?_
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    have hp : (1:ℝ) ≤ d := by exact_mod_cast h1
    have hv := Real.log_nonneg hp
    rw [abs_mul,abs_of_nonneg hv]
    exact (mul_le_of_le_one_left hv (hf d (Icc_subset_Icc le_rfl ht hd))).trans
      (Real.log_le_log (by linarith) (by exact_mod_cast h2.trans ht))
  rw [sum_const,Nat.card_Icc,nsmul_eq_mul,Nat.add_sub_cancel]

theorem short {X Y T : ℕ} {ε : ℝ} {f : ℕ → ℝ} (ht : 1 ≤ T) (hty : T ≤ Y)
    (hy : Y ≤ X) (hf : ∀ d ∈ Icc 1 X, |f d| ≤ 1)
    (he : ∀ k ∈ Icc T Y, |partialSum f k| ≤ ε) :
    |weighted f Y| ≤ 2*ε*Y*Real.log X + 2*(T:ℝ)^2*Real.log X := by
  have hl := Real.log_nonneg (by exact_mod_cast ht.trans (hty.trans hy) : (1:ℝ) ≤ X)
  have hp := (abs_nonneg _).trans (he T (mem_Icc.mpr ⟨le_rfl,hty⟩))
  have hv : ∀ k ∈ Icc T Y, |moment f Y - moment f k| ≤ 2*ε*Real.log X := by
    intro k hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    apply (variation (ht.trans h1) h2 (fun t h => he t (Icc_subset_Icc h1 le_rfl h))).trans
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast ht.trans hty)
      (by exact_mod_cast hy)) (by positivity)
  rw [layers]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ k ∈ range Y,
    (2*ε*Real.log X + if k < T then 2*T*Real.log X else 0))
  · refine sum_le_sum fun k hk => ?_
    split
    · next h =>
      apply (abs_sub_le _ (moment f T) _).trans
      apply add_le_add (hv T (mem_Icc.mpr ⟨le_rfl,hty⟩))
      apply (abs_sub _ _).trans
      have hb : (k:ℝ) ≤ T := by exact_mod_cast h.le
      have htx := hty.trans hy
      linarith only [rough htx hf,rough (h.le.trans htx) hf,mul_le_mul_of_nonneg_right hb hl]
    · next h =>
      rw [add_zero]
      exact hv k (mem_Icc.mpr ⟨le_of_not_gt h,(mem_range.mp hk).le⟩)
  · have hset : (range Y).filter (fun k => k < T) = range T := by
      ext k
      simp only [mem_filter,mem_range]
      exact ⟨And.right,fun h => ⟨h.trans_le hty,h⟩⟩
    rw [sum_add_distrib,← sum_filter,hset,sum_const,sum_const,card_range,card_range,
      nsmul_eq_mul,nsmul_eq_mul]
    exact le_of_eq (by ring)

open LevelHalf Paper7Cut SquareMain UniformTransfer

theorem unit_coeff (X d : ℕ) (hd : 0 < d) : |coeff X 1 d| ≤ 1 := by
  have h := ProgressionBridge.local_unit (X:=X) hd
  have hm : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 :=
    by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
  rw [coeff,one_mul,abs_mul,abs_of_nonneg h.1]
  exact (mul_le_of_le_one_left h.1 hm).trans h.2

theorem sum_form (X Y : ℕ) (v : ℕ → ℝ) :
    (∑ d ∈ Icc 2 Y, weight d*(v d*localFactor X d)) =
       -∑ d ∈ Icc 1 Y, v d*(coeff X 1 d*Real.log d) := by
  rw [← sum_neg_distrib]
  apply Eq.trans (b:=∑ d ∈ Icc 1 Y, weight d*(v d*localFactor X d))
  · apply sum_subset (Icc_subset_Icc (by decide) le_rfl)
    intro d hd hn
    simp only [mem_Icc] at hd hn
    rw [show d=1 by omega,weight_one,zero_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [coeff,one_mul,weight]
  ring

theorem full_form (X Y : ℕ) :
    (∑ d ∈ Icc 2 Y, weight d*localFactor X d) = -moment (coeff X 1) Y := by
  simpa only [one_mul,moment] using sum_form X Y (fun _ => 1)

end

#print axioms layers
#print axioms rough
#print axioms short
#print axioms unit_coeff
#print axioms sum_form
#print axioms full_form
end GoldbachZfcReduction.WeightedMoment
