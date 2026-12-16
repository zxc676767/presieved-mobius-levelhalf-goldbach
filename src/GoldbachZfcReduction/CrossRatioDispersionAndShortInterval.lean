/-
Module 10: Complete Placeholder-Free Proofs of the CRT Affine Cross-Ratio Phase Decoupling
Identity, Strict Monotonicity of the Short-Interval Shift Map (p < q), Finite Toeplitz-Schur
L2 Duality Bound for (r, 1)-Split Multi-Point Shifted Mobius Constellations, and the Exact
Odd-Target Vanishing & Generating-Function Square Identity for (2, 2)-Split Dubner Correlations.
Corresponds to Paper 7 Theorems 1.4(vi) & 1.5(iii) and exp170 Parts 1--3.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace GoldbachZfcReduction

open scoped BigOperators

/-! ### 1. Exact CRT Affine Cross-Ratio Lattice & Dual Phase Decoupling -/

/-- Joint affine lattice elimination (`Paper 7` Theorem 1.4(vi), `exp170` Part 1A):
    Whenever `u1 * v1 + p * m = X` and `u2 * v2 + q * m = X`, eliminating `m` forces
    `q * u1 * v1 - (q - p) * X = p * u2 * v2`, i.e., `q * u1 * v1 ≡ (q - p) * X (mod p * u2)`. -/
theorem crt_affine_joint_divisibility {u1 v1 u2 v2 p q m X : Int}
    (h1 : u1 * v1 + p * m = X) (h2 : u2 * v2 + q * m = X) :
    q * u1 * v1 - (q - p) * X = p * u2 * v2 := by
  calc
    q * u1 * v1 - (q - p) * X
      = q * (u1 * v1 + p * m) - q * p * m - (q - p) * X := by ring
    _ = q * X - p * (q * m) - (q - p) * X := by rw [h1]; ring
    _ = q * X - p * (X - u2 * v2) - (q - p) * X := by
          have hqm : q * m = X - u2 * v2 := by linarith
          rw [hqm]
    _ = p * u2 * v2 := by ring

/-- Exact integer numerator identity for CRT dual phase decoupling (`Paper 7` Theorem 1.4(vi)):
    If `q_inv` is an inverse of `q` modulo `p * u2` (`q * q_inv = 1 + k * (p * u2)`), then
    `h * (q - p) * X * q_inv * u1_inv` splits into a `q`-free term `h * X * u1_inv`, minus
    `p` times the `p`-free numerator `h * X * q_inv * u1_inv`, plus an integer multiple of `p * u2`. -/
theorem crt_cross_ratio_phase_numerator_split
    (h p q u2 X q_inv u1_inv k : Int)
    (hq : q * q_inv = 1 + k * (p * u2)) :
    h * (q - p) * X * q_inv * u1_inv =
      h * X * u1_inv - p * (h * X * q_inv * u1_inv) + (h * k * X * u1_inv) * (p * u2) := by
  calc
    h * (q - p) * X * q_inv * u1_inv
      = h * X * u1_inv * (q * q_inv) - p * (h * X * q_inv * u1_inv) := by ring
    _ = h * X * u1_inv * (1 + k * (p * u2)) - p * (h * X * q_inv * u1_inv) := by rw [hq]
    _ = h * X * u1_inv - p * (h * X * q_inv * u1_inv) + (h * k * X * u1_inv) * (p * u2) := by ring

/-- Fractional form over `Real` (`p != 0`, `u2 != 0`): dividing by `p * u2` separates `(p, q)`
    additively modulo `1` into `(h * X * u1_inv)/(p * u2) - (h * X * q_inv * u1_inv)/u2 + Z`. -/
theorem crt_cross_ratio_phase_split_real
    (h p q u2 X q_inv u1_inv k : Int)
    (hp : (p : Real) ≠ 0) (hu2 : (u2 : Real) ≠ 0)
    (hq : q * q_inv = 1 + k * (p * u2)) :
    ((h * (q - p) * X * q_inv * u1_inv : Int) : Real) / ((p : Real) * (u2 : Real)) =
      ((h * X * u1_inv : Int) : Real) / ((p : Real) * (u2 : Real)) -
      ((h * X * q_inv * u1_inv : Int) : Real) / (u2 : Real) +
      ((h * k * X * u1_inv : Int) : Real) := by
  have hnum := congrArg (fun z : Int => (z : Real))
    (crt_cross_ratio_phase_numerator_split h p q u2 X q_inv u1_inv k hq)
  push_cast at hnum ⊢
  have hpu : (p : Real) * (u2 : Real) ≠ 0 := mul_ne_zero hp hu2
  field_simp [hp, hu2, hpu]
  rw [hnum]
  ring

/-! ### 2. Strict Monotonicity of the Short-Interval Cross-Ratio Shift Map (`p < q`) -/

/-- Short-interval progression starting-point map `Y(n) = n - (q - p) * floor((X0 - n) / p)`. -/
def crossRatioStart (p q X0 n : Nat) : Int :=
  (n : Int) - ((q : Int) - (p : Int)) * (((X0 - n) / p : Nat) : Int)

/-- Strict monotonicity & injectivity of `crossRatioStart` whenever `p < q` (`exp170` Part 2A):
    `n1 < n2 => crossRatioStart p q X0 n1 < crossRatioStart p q X0 n2`, guaranteeing
    multiplicity `<= 1` with zero loss of `p` when summing over `n1`. -/
theorem crossRatioStart_strictMono {p q X0 n1 n2 : Nat}
    (hpq : p < q) (hn : n1 < n2) :
    crossRatioStart p q X0 n1 < crossRatioStart p q X0 n2 := by
  unfold crossRatioStart
  have hsub : X0 - n2 ≤ X0 - n1 := by omega
  have hdiv : (X0 - n2) / p ≤ (X0 - n1) / p := Nat.div_le_div_right hsub
  have hdiv_int : (((X0 - n2) / p : Nat) : Int) ≤ (((X0 - n1) / p : Nat) : Int) := by
    exact_mod_cast hdiv
  have hqp_nonneg : (0 : Int) ≤ (q : Int) - (p : Int) := by omega
  have hmul : ((q : Int) - (p : Int)) * (((X0 - n2) / p : Nat) : Int) ≤
      ((q : Int) - (p : Int)) * (((X0 - n1) / p : Nat) : Int) :=
    mul_le_mul_of_nonneg_left hdiv_int hqp_nonneg
  have hn_int : (n1 : Int) < (n2 : Int) := by exact_mod_cast hn
  linarith

/-! ### 3. Finite Symmetric Toeplitz-Schur L2 Duality Bound for `(r, 1)`-Split Constellations -/

/-- Symmetric finite Schur inequality (`Paper 7` Theorem 1.5(iii)):
    For any symmetric nonnegative kernel `K x y = K y x >= 0` on a finite set `I`,
    `sum_{x, y in I} 2 * c(x) * c(y) * K(x, y) <= sum_{x in I} c(x)^2 * (2 * sum_{y in I} K(x, y))`. -/
theorem finite_symmetric_schur_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (c : ι → Real) (K : ι → ι → Real)
    (hK_nonneg : ∀ x ∈ I, ∀ y ∈ I, 0 ≤ K x y)
    (hK_symm : ∀ x ∈ I, ∀ y ∈ I, K x y = K y x) :
    (∑ x ∈ I, ∑ y ∈ I, (2 * c x * c y) * K x y) ≤
      ∑ x ∈ I, (c x) ^ 2 * (2 * ∑ y ∈ I, K x y) := by
  have hdiff : (0 : Real) ≤ ∑ x ∈ I, ∑ y ∈ I, (c x - c y) ^ 2 * K x y :=
    Finset.sum_nonneg (fun x hx => Finset.sum_nonneg (fun y hy =>
      mul_nonneg (sq_nonneg (c x - c y)) (hK_nonneg x hx y hy)))
  have hexp : ∑ x ∈ I, ∑ y ∈ I, (c x - c y) ^ 2 * K x y =
      (∑ x ∈ I, ∑ y ∈ I, (c x) ^ 2 * K x y) +
      (∑ x ∈ I, ∑ y ∈ I, (c y) ^ 2 * K x y) -
      (∑ x ∈ I, ∑ y ∈ I, (2 * c x * c y) * K x y) := by
    have h1 : ∑ x ∈ I, ∑ y ∈ I, (c x - c y) ^ 2 * K x y =
        ∑ x ∈ I, ∑ y ∈ I, (((c x) ^ 2 * K x y + (c y) ^ 2 * K x y) - (2 * c x * c y) * K x y) := by
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _; ring
    rw [h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hswap : ∑ x ∈ I, ∑ y ∈ I, (c y) ^ 2 * K x y =
      ∑ x ∈ I, ∑ y ∈ I, (c x) ^ 2 * K x y := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y hy
    apply Finset.sum_congr rfl; intro x hx
    rw [hK_symm x hx y hy]
  have hfactor : ∑ x ∈ I, (c x) ^ 2 * (2 * ∑ y ∈ I, K x y) =
      2 * (∑ x ∈ I, ∑ y ∈ I, (c x) ^ 2 * K x y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.mul_sum]
    ring
  linarith

/-! ### 4. `(2, 2)`-Split Dubner Odd-Target Vanishing & Generating-Function Square Identity -/

/-- Every even integer `2 * k` satisfies `4 | 2 * k` or `4 | (2 * k + 2)`. -/
theorem even_or_add_two_dvd_four (k : Nat) :
    4 ∣ (2 * k) ∨ 4 ∣ (2 * k + 2) := by
  omega

/-- For any arithmetic function `mu : Nat -> Int` vanishing on multiples of `4` (such as the
    classical Mobius function), the twin product `tau(a) = mu(a) * mu(a + 2)` vanishes on all
    even arguments `a = 2 * k`. -/
theorem twin_mobius_even_eq_zero (mu : Nat → Int)
    (h4 : ∀ m : Nat, 4 ∣ m → mu m = 0) (k : Nat) :
    mu (2 * k) * mu (2 * k + 2) = 0 := by
  rcases even_or_add_two_dvd_four k with h | h
  · rw [h4 (2 * k) h, zero_mul]
  · rw [h4 (2 * k + 2) h, mul_zero]

/-- Pointwise vanishing of every `(2, 2)`-split Dubner summand at odd targets `X = 2 * m + 1`
    (`Paper 7` Theorem 1.5(iii), `exp170` Part 2B). -/
theorem dubner_four_tuple_odd_target_eq_zero (mu : Nat → Int)
    (h4 : ∀ m : Nat, 4 ∣ m → mu m = 0) (m n : Nat) (hn : n ≤ 2 * m + 1) :
    (mu n * mu (n + 2)) * (mu (2 * m + 1 - n) * mu (2 * m + 1 - n + 2)) = 0 := by
  by_cases hpar : n % 2 = 0
  · have hk : n = 2 * (n / 2) := by omega
    rw [hk, twin_mobius_even_eq_zero mu h4 (n / 2), zero_mul]
  · have hk2 : 2 * m + 1 - n = 2 * ((2 * m + 1 - n) / 2) := by omega
    rw [hk2, twin_mobius_even_eq_zero mu h4 ((2 * m + 1 - n) / 2), mul_zero]

/-- Finite Laplace / polynomial generating-function square identity (`Paper 7` Eq. (1.21)):
    `(sum_{a in A} tau(a) * w^a)^2 = sum_{a in A} sum_{b in A} (tau(a) * tau(b)) * w^(a + b)`. -/
theorem dubner_generating_square_identity (A : Finset Nat) (tau : Nat → Real) (w : Real) :
    (∑ a ∈ A, tau a * w ^ a) ^ 2 =
      ∑ a ∈ A, ∑ b ∈ A, (tau a * tau b) * w ^ (a + b) := by
  rw [sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [pow_add]
  ring

end GoldbachZfcReduction
