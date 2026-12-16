import ShiftPhase

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftDavenport
noncomputable section
open Filter Finset Real UniformTransfer QuarterRange SquareScales ShiftPhase Paper7Davenport

theorem project (hd : PrefixBound) {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ M : ℕ, start T ≤ M → M ≤ T →
      ∀ α ∈ Set.Icc (0:ℝ) 1,
      ‖∑ d ∈ Ioc (start T) M, term α d‖ ≤ C*M*log T/(log T)^A := by
  obtain ⟨K,hk,hK⟩ := hd A ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp hK
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨4*K*12^A,by positivity,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (N:ℝ)),absorb A] with T h hT
  intro M hm hu α hα
  have hl : 0 < log T := by linarith [hT.2.1]
  have hp : (0:ℝ) < T := by exact_mod_cast (by linarith [hT.1] : 0 < T)
  have hx : root T (1/12) ≤ (M:ℝ) :=
    (Nat.lt_floor_add_one _).le.trans (by rw [start] at hm; exact_mod_cast hm)
  have hn : N ≤ M := by exact_mod_cast (show (N:ℝ) ≤ root T (1/12) from h).trans hx
  have hi := log_le_log (rpow_pos_of_pos hp (1/12)) hx
  rw [log_rpow hp] at hi
  have hh : 0 < log M := by linarith
  have hlog := log_le_log ((rpow_pos_of_pos hp (1/12)).trans_le hx)
    (show (M:ℝ) ≤ T by exact_mod_cast hu)
  have hv := rpow_le_rpow hl.le (by linarith : log T ≤ 12*log M) ha.le
  rw [mul_rpow (by norm_num) hh.le] at hv
  apply (ShiftPhase.interval hm α (by positivity) (hN M hn α hα)).trans
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hq := mul_le_mul hlog hv (by positivity) hl.le
  linarith only [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ K*M)]

theorem spectrum (hd : Paper7Joint.Davenport) {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ α : ℝ,
      ‖ShiftWave.wave T (start T) α‖ ≤ C*scale T A := by
  obtain ⟨K,hk,hK⟩ := project (Paper7Joint.to_maximal hd) (A:=A+2) (by linarith)
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [hK,absorb A] with T h ht
  intro α
  have hl : 0 < log T := by linarith [ht.2.1]
  rw [decompose,norm_neg]
  apply (norm_sum_le _ _).trans
  let B := K*T*log T/(log T)^(A+2)
  have hb : 0 ≤ B := by unfold B; positivity
  have hh : (∑ j ∈ Icc 1 T, (j:ℝ)⁻¹) ≤ 2*log T :=
    (DivisorTail.harmonic T).trans (by linarith [ht.2.1])
  have he : B*(2*log T) = 2*K*scale T A := by
    unfold B scale
    rw [rpow_add hl,show (log T)^(2:ℝ) = (log T)^2 by norm_cast]
    field_simp
    ring
  apply le_trans _ ((mul_le_mul_of_nonneg_left hh hb).trans he.le)
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  by_cases hM : start T ≤ T/e
  · apply (h _ hM (Nat.div_le_self T e) _
      ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩).trans
    have hv := MertensBounds.quotient_le T e
    unfold B
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ K*log T)]
  rw [Ioc_eq_empty_of_le (le_of_not_ge hM),sum_empty,norm_zero]
  positivity

end

#print axioms project
#print axioms spectrum
end GoldbachZfcReduction.ShiftDavenport
