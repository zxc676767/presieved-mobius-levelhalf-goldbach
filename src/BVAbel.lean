import BVWeights

set_option autoImplicit false
namespace GoldbachZfcReduction.BVAbel
noncomputable section
open Finset
def moment (f : ℕ → ℝ) (n : ℕ) := ∑ r ∈ Icc 1 n, (r:ℝ)*f r

theorem step {n : ℕ} {M v K : ℝ} (hk : 0 ≤ K)
    (h : M + (n+1:ℝ)*v ≤ K*(n+1:ℝ)) :
    M/((n:ℝ)+1) + v ≤ (M+(n+1:ℝ)*v)/((n:ℝ)+1+1) + K*((n:ℝ)+1)⁻¹ := by
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ n+1),
    mul_nonneg hk (by positivity : (0:ℝ) ≤ n+1)]

theorem cumulative {f : ℕ → ℝ} {K : ℝ} (hk : 0 ≤ K) (n : ℕ)
    (h : ∀ j ∈ Icc 1 n, moment f j ≤ K*j) :
    (∑ r ∈ Icc 1 n, f r) ≤ moment f n / ((n:ℝ)+1) +
      K * ∑ j ∈ Icc 1 n, (j:ℝ)⁻¹ := by
  induction n with
  | zero => simp [moment]
  | succ n ih =>
    have ht := h (n+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
    have hs : moment f (n+1) = moment f n + ((n:ℝ)+1)*f (n+1) := by
      rw [moment,moment,sum_Icc_succ_top (by omega),Nat.cast_succ]
    rw [hs,Nat.cast_succ] at ht
    have hi := ih fun j hj => h j (Icc_subset_Icc le_rfl (Nat.le_succ _) hj)
    rw [hs,Nat.cast_succ,sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),
      Nat.cast_succ,mul_add]
    linarith only [hi,step hk ht]

theorem partial_sum {f : ℕ → ℝ} {K : ℝ} (hk : 0 ≤ K) {Q X : ℕ}
    (hu : Q ≤ X) (hl : 1 ≤ Real.log X) (h : ∀ j ∈ Icc 1 Q, moment f j ≤ K*j) :
    (∑ r ∈ Icc 1 Q, f r) ≤ 3*K*Real.log X := by
  by_cases hq : Q = 0
  · subst Q; simp; exact mul_nonneg (by positivity) (by linarith)
  have ht := h Q (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have he : moment f Q / ((Q:ℝ)+1) ≤ K := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ho := Real.log_le_log (show (0:ℝ) < Q by positivity) (by exact_mod_cast hu : (Q:ℝ) ≤ X)
  apply (cumulative hk Q h).trans
  have hv := mul_le_mul_of_nonneg_left
    ((DivisorTail.harmonic Q).trans (by linarith : 1 + Real.log Q ≤ 2*Real.log X)) hk
  nlinarith

end

#print axioms step
#print axioms cumulative
#print axioms partial_sum
end GoldbachZfcReduction.BVAbel
