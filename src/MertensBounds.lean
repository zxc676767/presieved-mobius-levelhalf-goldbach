import MertensRectangle

/- Local hypotheses on opposite sides of the hyperbola. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.MertensBounds
noncomputable section
open Finset MertensIdentity MertensRectangle LogMoment ModThree

def Window (D X : ℕ) (θ : ℝ) : Prop :=
  ∀ n ∈ Icc D X, |S n| ≤ θ*n

theorem quotient_le (X k : ℕ) : (↑(X/k:ℕ):ℝ) ≤ X*(k:ℝ)⁻¹ := by
  by_cases hk : k = 0
  · simp [hk]
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self X k

theorem columns {D X Z : ℕ} {g : ℕ → ℝ} {θ W : ℝ}
    (hd : D = X/(Z+1)) (ht : 0 ≤ θ) (hw : 0 ≤ W) (hs : Window D X θ)
    (hg : ∀ k ∈ Icc 1 Z, |g k| ≤ W) :
    |column g X D Z| ≤ 2*θ*X*W*(1+Real.log Z) := by
  have hu : D ≤ X := by rw [hd]; exact Nat.div_le_self _ _
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (DivisorTail.harmonic Z)
    (by positivity : 0 ≤ 2*θ*X*W))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hv := left hd hk
  have h1 := hs _ (mem_Icc.mpr ⟨hv,Nat.div_le_self _ _⟩)
  have h2 := hs _ (mem_Icc.mpr ⟨le_rfl,hu⟩)
  have he := (show (D:ℝ) ≤ (↑(X/k:ℕ):ℝ) by exact_mod_cast hv).trans (quotient_le X k)
  have hh := (abs_sub _ _).trans (add_le_add
    (h1.trans (mul_le_mul_of_nonneg_left (quotient_le X k) ht))
    (h2.trans (mul_le_mul_of_nonneg_left he ht)))
  rw [abs_mul]
  refine (mul_le_mul (hg k hk) hh (abs_nonneg _) hw).trans ?_
  exact le_of_eq (by ring)

theorem rows {D X : ℕ} {ξ : ℝ} (hu : D ≤ X) (hp : 0 ≤ ξ)
    (he : ∀ d ∈ Icc 1 D, |err (X/d)| ≤ ξ*(↑(X/d:ℕ):ℝ)) :
    |row errorWeight X D| ≤ ξ*X*(1+Real.log X) := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (KernelMass.harmonic_le hu)
    (by positivity : 0 ≤ ξ*X))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [error_sum,abs_mul,mul_assoc]
  exact (mul_le_of_le_one_left (abs_nonneg _) (unit d)).trans
    ((he d hd).trans (mul_le_mul_of_nonneg_left (quotient_le X d) hp))

theorem start {D X : ℕ} (hd : 1 ≤ D) (hu : D ≤ X) :
    |drift mu D| ≤ D*Real.log X := by
  have hl : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hd)
  have hv := Real.log_le_log (by exact_mod_cast hd : (0:ℝ) < D)
    (by exact_mod_cast hu : (D:ℝ) ≤ X)
  unfold drift moment partialSum
  rw [sum_mul,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ Icc 1 D, Real.log X := by
      refine sum_le_sum fun d ht => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp ht
      have h3 := Real.log_nonneg (by exact_mod_cast h1 : (1:ℝ) ≤ d)
      have h4 := Real.log_le_log (by exact_mod_cast h1 : (0:ℝ) < d)
        (by exact_mod_cast h2 : (d:ℝ) ≤ D)
      rw [← mul_sub,abs_mul,abs_of_nonpos (sub_nonpos.mpr h4)]
      exact (mul_le_of_le_one_left (by linarith) (unit d)).trans (by linarith)
    _ = _ := by simp [Nat.card_Icc]

theorem drift_estimate {D X : ℕ} {θ : ℝ} (hd : 1 ≤ D) (hu : D ≤ X) (ht : 0 ≤ θ)
    (hs : Window D X θ) :
    |drift mu X| ≤ D*Real.log X + θ*X*(Real.log X-Real.log D) := by
  have h : ∀ i ∈ Icc D X, |partialSum mu i| ≤ θ*X := fun i hi =>
    (hs i hi).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Icc.mp hi).2) ht)
  rw [add_comm]
  apply le_trans _ (add_le_add (control hd hu h) (start hd hu))
  simpa only [sub_add_cancel] using abs_add_le (drift mu X - drift mu D) (drift mu D)

end

#print axioms quotient_le
#print axioms columns
#print axioms rows
#print axioms start
#print axioms drift_estimate
end GoldbachZfcReduction.MertensBounds
