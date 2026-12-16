import GcdMass

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdSavings
noncomputable section
open Finset Real Filter DivisorTail KernelSupport SquareScales
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

variable {X a : ℕ} {A C : ℝ}

theorem tau_one (ha : 0 < a) : 1 ≤ tau a := by
  have ht : 1 ≤ a.divisors.card :=
    card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,ha.ne'⟩⟩
  unfold tau
  exact_mod_cast ht

theorem size (hx : 1 ≤ X) (hu : (a:ℝ) ≤ root X (1/768)) : a ≤ X := by
  have hp : (1:ℝ) ≤ X := by exact_mod_cast hx
  apply (Nat.cast_le (α:=ℝ)).mp
  exact hu.trans ((rpow_le_rpow_of_exponent_le hp (by norm_num : (1:ℝ)/768 ≤ 1)).trans_eq (rpow_one _))

theorem power (hx : 1 ≤ X) :
    √(root X (1/48)) = root X (1/768) * root X (1/128) * root X (1/768) := by
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X from hx)
  unfold root
  rw [sqrt_eq_rpow,← rpow_mul hp.le,← rpow_add hp,← rpow_add hp]
  norm_num

theorem bound (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ a : ℕ, 0 < a → (a:ℝ) ≤ root X (1/768) →
      a*((exceptional a).card:ℝ)/√(root X (1/48)) ≤ C/(log X)^A := by
  obtain ⟨C,hc,hC⟩ := ExceptionalCount.scaled
  refine ⟨C,hc,?_⟩
  filter_upwards [margin A (1/768) (by norm_num),eventually_ge_atTop 2] with X hr hx
  have hp : (1:ℝ) < X := by exact_mod_cast (show 1 < X from hx)
  have hl := log_pos hp
  have h0 : (0:ℝ) < X := by linarith
  intro a ha hu
  have hm := (size (by omega) hu).trans (Nat.le_self_pow (by decide : 2 ≠ 0) X)
  have ht := hC X a hx ha hm
  have hs : (log X)^A ≤ root X (1/768) := by linarith [rpow_pos_of_pos hl A]
  rw [div_le_div_iff₀ (by unfold root;positivity) (by positivity),power (by omega)]
  apply le_trans (mul_le_mul (mul_le_mul hu ht (by positivity) (by unfold root;positivity))
    hs (by positivity) (by unfold root;positivity))
  exact le_of_eq (by ring)

theorem absorb {L R S : ℝ} (hl : 1 ≤ L) (hc : 0 ≤ C)
    (hb : R/S ≤ C/L^(A+6)) :
    R*(1+L)^3/S ≤ 8*C/L^(A+3) := by
  have hp : 0 < L := by linarith
  have he : (2*L)^3*L^(A+3) = 8*L^(A+6) := by
    rw [mul_pow,mul_assoc,← Real.rpow_natCast L 3,← Real.rpow_add hp]
    norm_num
    ring_nf
  rw [mul_div_right_comm]
  apply le_trans (mul_le_mul hb (pow_le_pow_left₀ (by positivity) (by linarith : 1+L ≤ 2*L) 3)
    (by positivity) (by positivity))
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,he]
  exact le_of_eq (by ring)

end

#print axioms tau_one
#print axioms size
#print axioms power
#print axioms bound
#print axioms absorb
end GoldbachZfcReduction.GcdSavings
