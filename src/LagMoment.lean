import LineQuadratic

set_option autoImplicit false
namespace GoldbachZfcReduction.LagMoment
noncomputable section
open Finset Real Filter VaughanDivisors DivisorTail
open scoped Classical

theorem nonneg (m : ℕ) : 0 ≤ tau m := by unfold tau; positivity

theorem mono {m n : ℕ} (hd : m ∣ n) (hn : 0 < n) : tau m ≤ tau n := by
  have hs : m.divisors ⊆ n.divisors := fun _ hx =>
    Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hx).1 hd,hn.ne'⟩
  unfold tau
  exact_mod_cast card_le_card hs

theorem harmonic_power (k X : ℕ) :
    ∑ n ∈ Icc 1 X, tau n ^ k * (n:ℝ)⁻¹ ≤ H X ^ (2^k : ℕ) := by
  induction k generalizing X with
  | zero => simpa [H] using DivisorTail.harmonic X
  | succ k ih =>
    let f := fun n : ℕ => tau n ^ k * (n:ℝ)⁻¹
    have hf (n) : 0 ≤ f n := mul_nonneg (pow_nonneg (nonneg n) _) (by positivity)
    calc
      _ ≤ ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, f d * f (n/d) := by
        refine sum_le_sum fun n _ => ?_
        have he : tau n ^ (k+1) * (n:ℝ)⁻¹ =
            ∑ _d ∈ n.divisors, tau n ^ k * (n:ℝ)⁻¹ := by
          rw [sum_const,nsmul_eq_mul,pow_succ',mul_assoc,tau]
        rw [he]
        refine sum_le_sum fun d hd => ?_
        have h := submul d (n/d)
        have hh := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
        rw [hh] at h
        dsimp [f]
        rw [mul_mul_mul_comm,← mul_inv,← Nat.cast_mul,hh,← mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nonneg _) h _) (by positivity)
      _ ≤ (∑ d ∈ Icc 1 X, f d) * H X ^ (2^k : ℕ) := by
        rw [CoprimeKernel.exchange X (fun d a => f d * f a),sum_mul]
        refine sum_le_sum fun d _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((ih _).trans
          (pow_le_pow_left₀ (hpos _) (hmono (Nat.div_le_self X d)) _)) (hf _)
      _ ≤ _ := by
        rw [pow_succ 2 k,pow_mul,pow_two]
        exact mul_le_mul_of_nonneg_right (ih X) (pow_nonneg (hpos _) _)

theorem power (k X : ℕ) :
    ∑ n ∈ Icc 1 X, tau n ^ k ≤ X * H X ^ (2^k : ℕ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_power k X) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hp : 0 < n := (mem_Icc.mp hn).1
  have ht : (n:ℝ) ≤ X := Nat.cast_le.mpr (mem_Icc.mp hn).2
  rw [mul_left_comm,← div_eq_mul_inv]
  exact le_mul_of_one_le_right (pow_nonneg (nonneg _) _)
    ((one_le_div (by positivity)).mpr ht)

end

#print axioms nonneg
#print axioms mono
#print axioms harmonic_power
#print axioms power
end GoldbachZfcReduction.LagMoment
