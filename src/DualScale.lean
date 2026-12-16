import DualOdd

set_option autoImplicit false
namespace GoldbachZfcReduction.DualScale
noncomputable section
open Filter Finset Real SquareScales QuarterRange UniformTransfer CoprimeKernel

theorem startup {T : ℕ} {A : ℝ} (h : 1 ≤ T) (hl : 1 ≤ log T)
    (hm : (log T)^A ≤ root T (1/24)/2) {n : ℕ} (hn : start T ≤ n) :
    (root T (1/48)+1)^2 / ((n:ℝ)+1) ≤ 4/(log T)^A := by
  have hT : (1:ℝ) ≤ T := by exact_mod_cast h
  have hp : 0 < log T := by linarith
  have hx : 1 ≤ root T (1/48) := one_le_rpow hT (by norm_num)
  have hs : (root T (1/48)+1)^2 ≤ 4*root T (1/24) := by
    have he : root T (1/48)^2 = root T (1/24) := by
      rw [sq,root,root,← rpow_add (by positivity)]
      norm_num
    nlinarith only [hx,he,sq_nonneg (root T (1/48)-1)]
  have hv : root T (1/12) ≤ (n:ℝ) := (Nat.lt_floor_add_one _).le.trans
    (by rw [start] at hn; exact_mod_cast hn)
  have he : root T (1/24)*root T (1/24) = root T (1/12) := by
    unfold root
    rw [← rpow_add (by positivity)]
    norm_num
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : (log T)^A ≤ root T (1/24) := hm.trans (half_le_self (by unfold root; positivity))
  apply (mul_le_mul hs hh (by positivity) (by unfold root; positivity)).trans
  rw [mul_assoc,he]
  linarith

theorem window {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ n : ℕ, start T ≤ n →
      |DualOdd.oddSum n| ≤ C/(log T)^A := by
  obtain ⟨K,hk,hK⟩ := PerronDecay.ordinary_decay A ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp hK
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/48)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨2*(K*48^A)+4,by positivity,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (N:ℝ)),margin A (1/24) (by norm_num),
    absorb A] with T h hn hx
  intro n hu
  have hl := hx.2.1
  have hp : 0 < log T := by linarith
  have hT : 1 ≤ T := by linarith [hx.1]
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hm : 1 ≤ root T (1/48) := one_le_rpow ht' (by norm_num)
  have hb : ∀ u : ℕ, root T (1/48) ≤ u → |ordinary u| ≤ (K*48^A)/(log T)^A := by
    intro u hv
    have hu' : N ≤ u := by exact_mod_cast (show (N:ℝ) ≤ root T (1/48) from h).trans hv
    have he := log_le_log (by linarith : 0 < root T (1/48)) hv
    rw [root,log_rpow (by positivity)] at he
    have hf : log T / 48 ≤ log u := by linarith
    apply (hN u hu').trans
    apply (div_le_div_of_nonneg_left hk (by positivity : 0 < (log T/48)^A)
      (rpow_le_rpow (by positivity) hf ha.le)).trans
    rw [div_rpow hp.le (by norm_num),div_div_eq_mul_div]
  exact (DualOdd.iterate (by positivity) hm hb n).trans
    ((add_le_add le_rfl (startup hT hl hn hu)).trans (le_of_eq (by ring)))

end

#print axioms startup
#print axioms window
end GoldbachZfcReduction.DualScale
