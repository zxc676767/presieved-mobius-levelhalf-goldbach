/-
Module 11: Complete Placeholder-Free Proofs of Mod-3 Bipartite Prime-Pair Extinction on
3-Coprime Targets, Exact Rank-1 Off-Diagonal Gram Saturation of the Reflected Parity Lock,
Pointwise Prime-Side Annihilation & Collar Semiprime Positivity of the Bilateral Pure-Composite
Goldbach Kernel, and Disjoint Containment of the Complementary Short-Block Partition.
Corresponds to Paper 7 Theorems 1.4(vii) & 1.5(i) and exp170--exp171.
-/
import GoldbachZfcReduction.CompositeKernel
import GoldbachZfcReduction.ProjectiveCrossRatioTransfer

namespace GoldbachZfcReduction

open scoped BigOperators

/-! ### 1. Mod-3 Bipartite Prime-Pair Extinction on `3`-Coprime Targets (`exp170` Part 1B) -/

/-- Whenever `3` does not divide `X`, `p`, `q`, or `q2`, and `p ≢ q (mod 3)` (heterochiral primes
    mod `3`), **exact one** of the two projective cross-ratio arguments `X - p * q2` and
    `X - q * q2` is divisible by `3` (`exp170` Part 1B). -/
theorem mod_three_cross_ratio_extinction {X p q q2 : Int}
    (hX : X % 3 ≠ 0) (hp : p % 3 ≠ 0) (hq : q % 3 ≠ 0)
    (hpq : p % 3 ≠ q % 3) (hq2 : q2 % 3 ≠ 0) :
    ((X - p * q2) % 3 = 0 ∧ (X - q * q2) % 3 ≠ 0) ∨
    ((X - p * q2) % 3 ≠ 0 ∧ (X - q * q2) % 3 = 0) := by
  have h1 : (X - p * q2) % 3 = (X % 3 - ((p % 3) * (q2 % 3)) % 3) % 3 := by
    rw [Int.sub_emod, Int.mul_emod]
  have h2 : (X - q * q2) % 3 = (X % 3 - ((q % 3) * (q2 % 3)) % 3) % 3 := by
    rw [Int.sub_emod, Int.mul_emod]
  have hXb : 0 ≤ X % 3 ∧ X % 3 < 3 :=
    ⟨Int.emod_nonneg X (by decide), Int.emod_lt_of_pos X (by decide)⟩
  have hpb : 0 ≤ p % 3 ∧ p % 3 < 3 :=
    ⟨Int.emod_nonneg p (by decide), Int.emod_lt_of_pos p (by decide)⟩
  have hqb : 0 ≤ q % 3 ∧ q % 3 < 3 :=
    ⟨Int.emod_nonneg q (by decide), Int.emod_lt_of_pos q (by decide)⟩
  have hq2b : 0 ≤ q2 % 3 ∧ q2 % 3 < 3 :=
    ⟨Int.emod_nonneg q2 (by decide), Int.emod_lt_of_pos q2 (by decide)⟩
  have hX12 : X % 3 = 1 ∨ X % 3 = 2 := by omega
  have hp12 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hq12 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  have hq212 : q2 % 3 = 1 ∨ q2 % 3 = 2 := by omega
  rcases hX12 with hX1 | hX2 <;>
    rcases hp12 with hp1 | hp2 <;>
    rcases hq12 with hq1 | hq2' <;>
    rcases hq212 with h21 | h22 <;>
    first | omega | (rw [h1, h2]; simp only [*]; decide)

/-! ### 2. Exact Rank-1 Gram Saturation of the Reflected Parity Counterexample Lock -/

/-- Under a reflected multiplicative parity lock `f(p * m) = -f(m)` with `f(m)^2 = 1` on `Q`
    (`f_par(n) = lambda(X - n)` evaluated at `n = X - p * m`, `exp170` Part 1C), every Gram
    entry `G_{p, q}` (`p, q in P`) equals `|Q|` identically because `(-f(m)) * (-f(m)) = +1`. -/
theorem reflected_parity_lock_gram_entry
    (P Q : Finset Nat) (f : Nat → Real)
    (hmult : ∀ p ∈ P, ∀ m ∈ Q, f (p * m) = - f m)
    (hsq : ∀ m ∈ Q, (f m) ^ 2 = 1)
    {p q : Nat} (hp : p ∈ P) (hq : q ∈ P) :
    gramEntry Q (fun r m => f (r * m)) p q = (Q.card : Real) := by
  unfold gramEntry
  have hterm : ∀ m ∈ Q, f (p * m) * f (q * m) = (1 : Real) := by
    intro m hm
    rw [hmult p hp m hm, hmult q hq m hm]
    calc
      (-f m) * (-f m) = (f m) ^ 2 := by ring
      _ = 1 := hsq m hm
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact Rank-1 Off-Diagonal Gram Saturation (`exp170` Part 1C):
    `gramOffDiagSum = |P| * (|P| - 1) * |Q|`, achieving `100%` rank-1 operator saturation. -/
theorem reflected_parity_lock_offdiag_saturation
    (P Q : Finset Nat) (f : Nat → Real)
    (hmult : ∀ p ∈ P, ∀ m ∈ Q, f (p * m) = - f m)
    (hsq : ∀ m ∈ Q, (f m) ^ 2 = 1) :
    gramOffDiagSum P Q (fun r m => f (r * m)) =
      (P.card : Real) * (((P.card - 1 : Nat) : Real) * (Q.card : Real)) := by
  unfold gramOffDiagSum
  have hinner : ∀ p ∈ P,
      ∑ q ∈ P.erase p, gramEntry Q (fun r m => f (r * m)) p q =
        ((P.card - 1 : Nat) : Real) * (Q.card : Real) := by
    intro p hp
    have hq_const : ∀ q ∈ P.erase p,
        gramEntry Q (fun r m => f (r * m)) p q = (Q.card : Real) := by
      intro q hq
      exact reflected_parity_lock_gram_entry P Q f hmult hsq hp (Finset.mem_of_mem_erase hq)
    rw [Finset.sum_congr rfl hq_const, Finset.sum_const,
        Finset.card_erase_of_mem hp, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]

/-! ### 3. Bilateral Pure-Composite Goldbach Kernel (`Paper 7` Theorem 1.4(vii), `exp171` Part 1) -/

/-- Bilateral pure-composite Goldbach summand `W_L(n) * K_{U_L, V_L}(n) * W_R(m) * K_{U_R, V_R}(m)`. -/
noncomputable def bilateralCompositeSummand
    (UL VL YL UR VR YR : Nat) (WL WR : Nat → Real) (n m : Nat) : Real :=
  (WL n * K_UV UL VL YL n) * (WR m * K_UV UR VR YR m)

/-- Pointwise Two-Sided Prime Annihilation (`Paper 7` Theorem 1.4(vii)):
    Whenever either `n` is prime (`1 + k`) or `m` is prime (`k + 1`, including Chen's `1 + 2`),
    the bilateral pure-composite summand vanishes identically. -/
theorem bilateral_composite_prime_side_vanishes
    {UL VL YL UR VR YR n m : Nat} (WL WR : Nat → Real)
    (hUL : 1 ≤ UL) (hVL : 1 ≤ VL) (hYL : 1 ≤ YL)
    (hUR : 1 ≤ UR) (hVR : 1 ≤ VR) (hYR : 1 ≤ YR)
    (hprime : Nat.Prime n ∨ Nat.Prime m) :
    bilateralCompositeSummand UL VL YL UR VR YR WL WR n m = 0 := by
  unfold bilateralCompositeSummand
  rcases hprime with hn | hm
  · rw [K_UV_prime_eq_zero hn hUL hVL hYL]; ring
  · rw [K_UV_prime_eq_zero hm hUR hVR hYR]; ring

/-- Strict Positivity on the Bilateral Collar/Balanced Semiprime Block `B3_L x B3_R`:
    Since `K_UV < 0` on both left and right collar semiprimes while `W_L, W_R > 0`,
    every `2 + 2` collar Bézout representation `p1 * q1 + p2 * q2 = X` contributes `> 0`. -/
theorem bilateral_collar_semiprime_pos
    {UL VL YL UR VR YR n m : Nat} {WL WR : Nat → Real}
    (hWL : 0 < WL n) (hWR : 0 < WR m)
    (hKL : K_UV UL VL YL n < 0) (hKR : K_UV UR VR YR m < 0) :
    0 < bilateralCompositeSummand UL VL YL UR VR YR WL WR n m := by
  unfold bilateralCompositeSummand
  have h1 : WL n * K_UV UL VL YL n < 0 := mul_neg_of_pos_of_neg hWL hKL
  have h2 : WR m * K_UV UR VR YR m < 0 := mul_neg_of_pos_of_neg hWR hKR
  exact mul_pos_of_neg_of_neg h1 h2

/-! ### 4. Complementary Short-Block Partition (`Paper 7` Theorem 1.5(i), `exp171` Part 2A) -/

/-- Exact Complementary Short-Block Window Containment:
    If `X in [X0, X0 + H]` and `n in (j * H, (j + 1) * H]`, then `m = X - n` lies strictly
    inside `[X0 - (j + 1) * H, X0 + H - j * H)` of width `2 * H`. -/
theorem complementary_short_block_containment {X0 H X j n : Int}
    (hX_lo : X0 ≤ X) (hX_hi : X ≤ X0 + H)
    (hn_lo : j * H < n) (hn_hi : n ≤ (j + 1) * H) :
    X0 - (j + 1) * H ≤ X - n ∧ X - n < X0 + H - j * H := by
  constructor <;> linarith

/-- Disjointness / Uniqueness of the Short-Block Index `j` (`H > 0`):
    No integer `n` can belong to two distinct short blocks `(j1 * H, (j1 + 1) * H]` and
    `(j2 * H, (j2 + 1) * H]`, preventing double-counting in `Phi_H(alpha)`. -/
theorem short_block_index_unique {H j1 j2 n : Int}
    (hH : 0 < H)
    (h1_lo : j1 * H < n) (h1_hi : n ≤ (j1 + 1) * H)
    (h2_lo : j2 * H < n) (h2_hi : n ≤ (j2 + 1) * H) :
    j1 = j2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : j1 + 1 ≤ j2 := by omega
    have hmul : (j1 + 1) * H ≤ j2 * H := mul_le_mul_of_nonneg_right hle (le_of_lt hH)
    linarith
  · have hle : j2 + 1 ≤ j1 := by omega
    have hmul : (j2 + 1) * H ≤ j1 * H := mul_le_mul_of_nonneg_right hle (le_of_lt hH)
    linarith

end GoldbachZfcReduction
