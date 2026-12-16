import ShiftOff

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftExcept
noncomputable section
open Filter Finset Real UniformTransfer DualCounting ShiftSquare ShiftOff
open scoped Classical

def outliers (T : ℕ) (b : ℝ) := (block T).filter fun X =>
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1/6 ∧ scale T b < |DualMean.residual X u|

theorem choose (T : ℕ) (b : ℝ) :
    ∃ ε : ℕ → ℝ, valid T ε ∧ ∀ X ∈ outliers T b, scale T b < |target ε X| := by
  have hh (X : ℕ) : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1/6 ∧
      (X ∈ outliers T b → scale T b < |DualMean.residual X u|) := by
    by_cases hx : X ∈ outliers T b
    · obtain ⟨u,h0,h1,hu⟩ := (mem_filter.mp hx).2
      exact ⟨u,h0,h1,fun _ => hu⟩
    exact ⟨0,le_rfl,by norm_num,fun h => False.elim (hx h)⟩
  choose ε h0 h1 he using hh
  exact ⟨ε,fun X _ => ⟨h0 X,h1 X⟩,he⟩

theorem moment (T : ℕ) (b : ℝ) :
    ∃ ε : ℕ → ℝ, valid T ε ∧
      ((outliers T b).card:ℝ)*(scale T b)^2 ≤ normSq T (target ε) := by
  obtain ⟨ε,he,h⟩ := choose T b
  refine ⟨ε,he,?_⟩
  have hs : 0 ≤ scale T b := by
    have := log_natCast_nonneg T
    unfold scale; positivity
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show outliers T b ⊆ block T from filter_subset _ _) fun _ _ _ => sq_nonneg _)
  refine sum_le_sum fun X hx => ?_
  simpa only [sq_abs] using pow_le_pow_left₀ hs (h X hx).le 2

theorem saving {a b : ℝ} (h : whole (b+a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
      ((outliers T b).card:ℝ) ≤ C*T/(log T)^(2*a) := by
  obtain ⟨C,hc,hC⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [hC,absorb a] with T h ht
  obtain ⟨ε,he,hh⟩ := moment T b
  have hl : 0 < log T := by linarith [ht.2.1]
  have hp : 0 < (T:ℝ) := by exact_mod_cast (by linarith [ht.1] : 0 < T)
  apply le_of_mul_le_mul_right _ (by unfold scale; positivity : 0 < (scale T b)^2)
  apply (hh.trans (h ε he)).trans
  rw [unitCost,scale,scale,rpow_add hl,show (log T)^(2*a) = ((log T)^a)^2 by
    rw [mul_comm (2:ℝ)]; simpa using rpow_mul_natCast hl.le a 2]
  exact le_of_eq (by ring)

end

#print axioms choose
#print axioms moment
#print axioms saving
end GoldbachZfcReduction.ShiftExcept
