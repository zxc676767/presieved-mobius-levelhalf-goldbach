import BVSmall

set_option autoImplicit false
namespace GoldbachZfcReduction.BVMean
noncomputable section
open Filter Finset DirichletCharacter BVCharacter BVConductor
open BVAbel SquareScales UniformTransfer
open scoped Classical

def raw (X : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ r) :=
  (range (X+1)).sup' (nonempty_range_iff.mpr (by omega)) (fun t => ‖twist χ t‖)

def T (X N : ℕ) := ∑ r ∈ Icc 1 N,
  ((r:ℝ)/r.totient) * ∑ χ ∈ primitive r, raw X χ

/-- Vaughan's basic mean value bound restricted to N ≤ √X.
    The factor (log(X*N))^5 is at most 32*(log X)^5 in this range. -/
def BasicMean : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, 1 ≤ N → (N:ℝ) ≤ Real.sqrt X →
    T X N ≤ C*((X:ℝ)+root X (5/6)*N+Real.sqrt X*(N:ℝ)^2)*(Real.log X)^5

theorem comparison (X N : ℕ) :
    moment (weight X) N ≤ T X N + X := by
  have h : ∀ r ∈ Icc 1 N, ∀ χ ∈ primitive r,
      peak X χ ≤ raw X χ + (if r=1 then (X:ℝ) else 0) := by
    intro r hr χ hχ
    apply sup'_le
    intro t ht
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · exact le_sup' (fun t => ‖twist χ t‖) ht
    by_cases he : χ = 1
    · have hp : χ.conductor = r := (mem_filter.mp hχ).2
      have hr' : 0 < r := (mem_Icc.mp hr).1
      have hv := (χ.eq_one_iff_conductor_eq_one hr'.ne').mp he
      rw [if_pos he,if_pos (hp.symm.trans hv)]
      simpa using (show (t:ℝ) ≤ X by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ht))
    · rw [if_neg he,norm_zero]
      split <;> positivity
  have hk : ∀ r ∈ Icc 1 N, (r:ℝ)*weight X r ≤
      ((r:ℝ)/r.totient)*(∑ χ ∈ primitive r, raw X χ) + if r=1 then (X:ℝ) else 0 := by
    intro r hr
    have hh := sum_le_sum (h r hr)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hh
    rw [weight,mass,← mul_div_assoc,← div_mul_eq_mul_div]
    refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ r/r.totient)).trans ?_
    rw [mul_add]
    apply add_le_add le_rfl
    by_cases e : r = 1
    · subst r
      have ho : (primitive 1).card ≤ 1 := by
        simpa only [card_univ,size (by decide : 0 < 1),Nat.totient_one] using
          card_le_card (subset_univ (primitive 1))
      simp only [Nat.cast_one,Nat.totient_one,div_one,one_mul,if_true]
      exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast ho)
    · simp [e]
  apply (sum_le_sum hk).trans
  rw [sum_add_distrib,sum_ite_eq']
  unfold T
  split <;> simp

theorem scale_add {X : ℕ} (hl : 0 < Real.log X) (a b : ℝ) :
    (Real.log X)^b * scale X (a+b) = scale X a := by
  rw [scale,scale,Real.rpow_add hl]
  have hp := Real.rpow_pos_of_pos hl b
  field_simp
  ring

theorem small {X N : ℕ} {s H : ℝ} (hl : 1 ≤ Real.log X)
    (hd : (N:ℝ) ≤ (Real.log X)^(s+5))
    (hw : ∀ r : ℕ, 0 < r → (r:ℝ) ≤ (Real.log X)^(s+5) →
      weight X r ≤ H * scale X (s+(s+5))) :
    moment (weight X) N ≤ H * scale X s * N := by
  have hp : 0 < Real.log X := by linarith
  calc
    _ ≤ ∑ _r ∈ Icc 1 N, H * scale X s := by
      refine sum_le_sum fun r hr => ?_
      have hr' := (Nat.cast_le.mpr (mem_Icc.mp hr).2).trans hd
      apply (mul_le_mul hr' (hw r (mem_Icc.mp hr).1 hr') (weight_pos _ _)
        (by positivity)).trans
      rw [mul_left_comm,scale_add hp]
    _ = _ := by simp [mul_comm]

end

#print axioms comparison
#print axioms scale_add
#print axioms small
end GoldbachZfcReduction.BVMean
