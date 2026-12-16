import Paper7Hyperbola

set_option autoImplicit false
namespace GoldbachZfcReduction.DualExceptions
noncomputable section
open Filter Finset Real SquareScales UniformTransfer RoughTail

def loss (T D a p : ℕ) :=
  ∑ X ∈ (Icc 1 T).filter (fun X => p ∣ X), |highPart (X-a) D|

theorem point {B : ℝ} (hb : 0 ≤ B) (hB : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ B*root n (1/8))
    {T X : ℕ} (h : X ≤ T) (a D : ℕ) :
    |highPart (X-a) D| ≤ B * root T (1/8) * log T := by
  by_cases hh : 0 < X-a
  · exact RoughThin.pointwise hB hb hh ((Nat.sub_le X a).trans h) D
  rw [RoughTail.zero (show X-a ≤ D by omega),abs_zero]
  exact mul_nonneg (by unfold root; positivity) (log_natCast_nonneg _)

theorem estimate {B : ℝ} (hb : 0 ≤ B) (hB : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ B*root n (1/8))
    {T p : ℕ} (hp : 0 < p) (a D : ℕ) :
    loss T D a p ≤ (↑(T/p:ℕ):ℝ) * (B * root T (1/8) * log T) := by
  apply le_trans (b:=∑ _X ∈ (Icc 1 T).filter (fun X => p ∣ X), B * root T (1/8) * log T)
  · exact sum_le_sum fun X h => point hb hB (mem_Icc.mp (mem_filter.mp h).1).2 a D
  rw [DivisorTail.multiples 0 T hp (fun _ => B * root T (1/8) * log T)]
  simp

theorem uniform {A : ℝ} (_ha : 0 < A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℕ in atTop, ∀ p : ℕ, root T (1/4) ≤ p →
      ∀ a D : ℕ, loss T D a p ≤ B * scale T A := by
  obtain ⟨B,hb,hB⟩ := Paper4Divisors.divisor_growth
  refine ⟨B,hb.le,?_⟩
  filter_upwards [margin (A+1) (1/8) (by norm_num),absorb A] with T hm ht
  intro p hp a D
  have hT : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by linarith [ht.1])
  have h1 : 0 < p := by
    change 1 ≤ p
    exact_mod_cast (one_le_rpow hT (by norm_num : (0:ℝ) ≤ 1/4)).trans hp
  have hl : 0 < log T := by linarith [ht.2.1]
  have h2 : root T (1/8) * log T * (log T)^A ≤ p := by
    rw [mul_assoc,mul_comm (log T) _,← Real.rpow_add_one hl.ne']
    have hv : 0 ≤ root T (1/8) := by unfold root; positivity
    apply (mul_le_mul_of_nonneg_left (hm.trans (half_le_self hv)) hv).trans
    rw [root,← rpow_add (by positivity),show (1:ℝ)/8+1/8=1/4 by norm_num]
    exact hp
  apply (estimate hb.le hB h1 a D).trans
  have hh : (↑(T/p:ℕ):ℝ)*p ≤ T := by exact_mod_cast Nat.div_mul_le_self T p
  have hh' := (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (T/p))).trans hh
  rw [scale,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh' hb.le]

end

#print axioms point
#print axioms estimate
#print axioms uniform
end GoldbachZfcReduction.DualExceptions
