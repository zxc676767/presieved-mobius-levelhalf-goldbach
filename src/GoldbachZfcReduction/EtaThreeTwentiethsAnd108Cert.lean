/-
Module 21: `eta = 3 / 20` (`Omega <= 6`) Concrete Rough `Finset` Partition,
Coordinate-Convex Secant Dominance & Pure-Kernel `(10807 / 10000 : Rat) < k23Eta320RatCert 8 20 64`
Certificate (`> 1.0800`, Zero `native_decide`), Sparse Farey Single-Row Operator-Norm Floor,
and Unconditional Roughness-Free Skew Zero-Cone Dichotomy
Formalizes in the Lean 4 v4.15.0 + Mathlib4 kernel with zero placeholders and zero `native_decide`:
  1. Direction 1 (a): Computable integer ceiling `ceilThreeTwentiethsPow m = ceil(m^{3/20})`
     (`m^3 <= z^20`), `Omega(n) <= 6` empty-tail theorem (`cardFactors_le_six_of_pow3_le_pow20`),
     and 3-way disjoint `Finset` partition
       `siftedRoughSet = roughPrimeGoldbachSet ⊔ omega23RoughSet ⊔ omega456RoughSet`.
  2. Direction 1 (b): Coordinate-convex secant upper bound on `1 / (u * (C - u))` and pure-`Bool`
     (`Nat.ble` / `Nat.beq`) balanced binary-tree kernel `decide` proof of
       `(10807 / 10000 : Rat) < k23Eta320RatCert 8 20 64` and
       `(10800 / 10000 : Rat) < k23Eta320RatCert 8 20 64` (`+8.07%` spare margin).
  3. Direction 2: Single-row Euclidean operator-norm floor `‖A c‖_2^2 >= N * ‖c‖_2^2` on
     unexpanded-character sparse Farey sampling matrices (`Paper 7` Theorem 1.5(i)).
  4. Direction 3: Unconditional roughness-free skew dichotomy (`Paper 7` Theorem 1.4(iv)(d)):
     for EVERY non-prime-power `m' ∈ [2, V]` (requiring neither `U < m'.minFac` nor `Squarefree m'`)
     and prime `q > Y > V`, `K_UV U V Y (m' * q) = if m' <= U then -μ(m') * log(m' * q) else 0`.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.VonMangoldt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import GoldbachZfcReduction.SimplexCertificate
import GoldbachZfcReduction.UniversalZeroCone
import GoldbachZfcReduction.RoughFinsetPartitionAndMinZdCert
import GoldbachZfcReduction.NumericalCertAndHybridGramPhase
import GoldbachZfcReduction.PresieveRankBarrierAnd16x128Cert

open scoped BigOperators
open ArithmeticFunction

namespace GoldbachZfcReduction

/-! ### Part 1: Computable `ceil(m^{3/20})`, `Ω(n) ≤ 6` Empty-Tail Theorem, and `Finset` Partition -/

lemma pow3_lt_pow3_of_lt {a b : Nat} (h : a < b) : a ^ 3 < b ^ 3 := by
  have h1 : a + 1 ≤ b := h
  have h2 : (a + 1) ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by ring
  omega

lemma exists_pow3_le_pow20 (m : Nat) : ∃ z : Nat, m ^ 3 ≤ z ^ 20 := by
  refine ⟨m + 1, ?_⟩
  have h1 : m ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ m) 3
  have h2 : (m + 1) ^ 3 ≤ (m + 1) ^ 20 :=
    Nat.pow_le_pow_right (Nat.succ_pos m) (by decide : 3 ≤ 20)
  exact le_trans h1 h2

/-- Computable integer ceiling `⌈m^{3/20}⌉`, defined as the least `z : Nat` with `m ^ 3 ≤ z ^ 20`. -/
def ceilThreeTwentiethsPow (m : Nat) : Nat :=
  Nat.find (exists_pow3_le_pow20 m)

theorem pow3_le_ceilThreeTwentiethsPow_pow20 (m : Nat) :
    m ^ 3 ≤ (ceilThreeTwentiethsPow m) ^ 20 :=
  Nat.find_spec (exists_pow3_le_pow20 m)

theorem two_le_ceilThreeTwentiethsPow {m : Nat} (hm : 2 ≤ m) :
    2 ≤ ceilThreeTwentiethsPow m := by
  have hspec : m ^ 3 ≤ (ceilThreeTwentiethsPow m) ^ 20 := pow3_le_ceilThreeTwentiethsPow_pow20 m
  have hm3 : 8 ≤ m ^ 3 := by
    have : (2 : Nat) ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
    norm_num at this
    exact this
  by_contra hlt
  have h01 : ceilThreeTwentiethsPow m = 0 ∨ ceilThreeTwentiethsPow m = 1 := by omega
  rcases h01 with h0 | h1
  · rw [h0] at hspec; norm_num at hspec; omega
  · rw [h1] at hspec; norm_num at hspec; omega

/-- Empty `Ω ≥ 7` tail theorem at `η = 3 / 20`:
    Whenever `1 < n < twoN`, `1 ≤ z ≤ n.minFac`, and `twoN ^ 3 ≤ z ^ 20`, necessarily `Ω(n) ≤ 6`. -/
theorem cardFactors_le_six_of_pow3_le_pow20 {z n twoN : Nat}
    (_hn1 : 1 < n) (hnt : n < twoN) (hz1 : 1 ≤ z) (hz : z ≤ n.minFac) (h20 : twoN ^ 3 ≤ z ^ 20) :
    ArithmeticFunction.cardFactors n ≤ 6 := by
  have hn0 : n ≠ 0 := by omega
  have hpow : z ^ ArithmeticFunction.cardFactors n ≤ n := pow_cardFactors_le_of_le_minFac hn0 hz
  by_contra hgt
  have hge7 : 7 ≤ ArithmeticFunction.cardFactors n := by omega
  have hz7_le : z ^ 7 ≤ n :=
    le_trans (Nat.pow_le_pow_right (by omega : 0 < z) hge7) hpow
  have hz7_lt : z ^ 7 < twoN := lt_of_le_of_lt hz7_le hnt
  have hz21_lt : z ^ 21 < twoN ^ 3 := by
    have hcube := pow3_lt_pow3_of_lt hz7_lt
    have heq : (z ^ 7) ^ 3 = z ^ 21 := by ring
    omega
  have hz20_le : z ^ 20 ≤ z ^ 21 :=
    Nat.pow_le_pow_right (by omega : 0 < z) (by decide : 20 ≤ 21)
  omega

/-- Concrete `Finset` of `z`-rough `(Ω = 4, 5, 6)` Goldbach representations at `η = 3 / 20`. -/
def omega456RoughSet (twoN z : Nat) : Finset Nat :=
  (siftedRoughSet twoN z).filter
    (fun n =>
      ArithmeticFunction.cardFactors n = 4 ∨
      ArithmeticFunction.cardFactors n = 5 ∨
      ArithmeticFunction.cardFactors n = 6)

/-- Exact 3-way disjoint `Finset` cardinality partition at `η = 3 / 20` (`twoN ^ 3 ≤ z ^ 20`):
    `#siftedRoughSet = #roughPrimeGoldbachSet + #omega23RoughSet + #omega456RoughSet`. -/
theorem siftedRoughSet_card_partition_eta320 {twoN z : Nat}
    (hz1 : 1 ≤ z) (h20 : twoN ^ 3 ≤ z ^ 20) :
    (siftedRoughSet twoN z).card =
      (roughPrimeGoldbachSet twoN z).card +
        (omega23RoughSet twoN z).card +
        (omega456RoughSet twoN z).card := by
  have hdisj12 : Disjoint (roughPrimeGoldbachSet twoN z) (omega23RoughSet twoN z) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [roughPrimeGoldbachSet, omega23RoughSet, Finset.mem_filter] at hn1 hn2
    omega
  have hdisj123 :
      Disjoint (roughPrimeGoldbachSet twoN z ∪ omega23RoughSet twoN z) (omega456RoughSet twoN z) := by
    rw [Finset.disjoint_left]
    intro n hn12 hn456
    rw [Finset.mem_union] at hn12
    simp only [roughPrimeGoldbachSet, omega23RoughSet, omega456RoughSet, Finset.mem_filter]
      at hn12 hn456
    rcases hn12 with hn1 | hn2 <;> omega
  have hunion :
      (roughPrimeGoldbachSet twoN z ∪ omega23RoughSet twoN z) ∪ omega456RoughSet twoN z =
        siftedRoughSet twoN z := by
    ext n
    simp only [Finset.mem_union, roughPrimeGoldbachSet, omega23RoughSet, omega456RoughSet,
      Finset.mem_filter]
    constructor
    · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
    · intro hs
      have hIoo : n ∈ Finset.Ioo 1 twoN := (Finset.mem_filter.mp hs).1
      have hzmin : z ≤ n.minFac := (Finset.mem_filter.mp hs).2.1
      have hn1 : 1 < n := (Finset.mem_Ioo.mp hIoo).1
      have hnt : n < twoN := (Finset.mem_Ioo.mp hIoo).2
      have hge1 : 1 ≤ ArithmeticFunction.cardFactors n := one_le_cardFactors_of_one_lt hn1
      have hle6 : ArithmeticFunction.cardFactors n ≤ 6 :=
        cardFactors_le_six_of_pow3_le_pow20 hn1 hnt hz1 hzmin h20
      have hcases :
          ArithmeticFunction.cardFactors n = 1 ∨
            (ArithmeticFunction.cardFactors n = 2 ∨ ArithmeticFunction.cardFactors n = 3) ∨
            (ArithmeticFunction.cardFactors n = 4 ∨
             ArithmeticFunction.cardFactors n = 5 ∨
             ArithmeticFunction.cardFactors n = 6) := by
        omega
      rcases hcases with h1 | h23 | h456
      · exact Or.inl (Or.inl ⟨hs, h1⟩)
      · exact Or.inl (Or.inr ⟨hs, h23⟩)
      · exact Or.inr ⟨hs, h456⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]

/-- Real-valued sifted lower bound on `#fullGoldbachPrimeSet` at `z = ceilThreeTwentiethsPow twoN`. -/
theorem fullGoldbachPrimeSet_real_lb_at_eta320 {twoN : Nat} (h2 : 2 ≤ twoN) :
    ((fullGoldbachPrimeSet twoN).card : Real) ≥
      ((siftedRoughSet twoN (ceilThreeTwentiethsPow twoN)).card : Real) -
        ((omega23RoughSet twoN (ceilThreeTwentiethsPow twoN)).card : Real) -
        ((omega456RoughSet twoN (ceilThreeTwentiethsPow twoN)).card : Real) := by
  let z := ceilThreeTwentiethsPow twoN
  have hz2 : 2 ≤ z := two_le_ceilThreeTwentiethsPow h2
  have h20 : twoN ^ 3 ≤ z ^ 20 := pow3_le_ceilThreeTwentiethsPow_pow20 twoN
  have hpart := siftedRoughSet_card_partition_eta320 (by omega : 1 ≤ z) h20
  have hle := roughPrimeGoldbachSet_card_le_full twoN z
  have hpartR : ((siftedRoughSet twoN z).card : Real) =
      ((roughPrimeGoldbachSet twoN z).card : Real) + ((omega23RoughSet twoN z).card : Real) +
        ((omega456RoughSet twoN z).card : Real) := by
    exact_mod_cast hpart
  have hleR : ((roughPrimeGoldbachSet twoN z).card : Real) ≤
      ((fullGoldbachPrimeSet twoN).card : Real) := by
    exact_mod_cast hle
  linarith

/-! ### Part 2: Coordinate-Convex Secant Law & Pure-Kernel `10807 / 10000 < k23Eta320RatCert 8 20 64` -/

lemma inv_convex_secant {x1 x2 theta : Real}
    (hx1 : 0 < x1) (hx2 : 0 < x2) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) :
    1 / ((1 - theta) * x1 + theta * x2) ≤ (1 - theta) / x1 + theta / x2 := by
  have hxt : 0 < (1 - theta) * x1 + theta * x2 := by
    by_cases ht : theta = 0
    · rw [ht]; linarith
    · have ht_pos : 0 < theta := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith
  have hdiff :
      ((1 - theta) / x1 + theta / x2) - 1 / ((1 - theta) * x1 + theta * x2) =
        (theta * (1 - theta) * (x2 - x1) ^ 2) /
          (x1 * x2 * ((1 - theta) * x1 + theta * x2)) := by
    field_simp [ne_of_gt hx1, ne_of_gt hx2, ne_of_gt hxt]
    ring
  have hnn : 0 ≤ (theta * (1 - theta) * (x2 - x1) ^ 2) /
      (x1 * x2 * ((1 - theta) * x1 + theta * x2)) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg ht0 (by linarith)) (sq_nonneg _)
    · exact mul_nonneg (le_of_lt (mul_pos hx1 hx2)) (le_of_lt hxt)
  linarith

/-- Coordinate-convex secant dominance for the simplex integrand `u ↦ 1 / (u * (C - u))`,
    justifying the interior vertex-average upper bound (`Paper 4` Theorem 1.2(3)(b)). -/
theorem inv_prod_compl_convex_secant {u1 u2 C theta : Real}
    (hu1 : 0 < u1) (hu2 : 0 < u2) (hC1 : u1 < C) (hC2 : u2 < C)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) :
    let u := (1 - theta) * u1 + theta * u2
    1 / (u * (C - u)) ≤ (1 - theta) / (u1 * (C - u1)) + theta / (u2 * (C - u2)) := by
  intro u
  have hC_pos : 0 < C := lt_trans hu1 hC1
  have hu_pos : 0 < u := by
    dsimp [u]
    by_cases ht : theta = 0
    · rw [ht]; linarith
    · have ht_pos : 0 < theta := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith
  have hCu_eq : C - u = (1 - theta) * (C - u1) + theta * (C - u2) := by dsimp [u]; ring
  have hCu_pos : 0 < C - u := by
    rw [hCu_eq]
    by_cases ht : theta = 0
    · rw [ht]; linarith
    · have ht_pos : 0 < theta := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith
  have hs1 := inv_convex_secant hu1 hu2 ht0 ht1
  have hs2 := inv_convex_secant (by linarith : 0 < C - u1) (by linarith : 0 < C - u2) ht0 ht1
  rw [← hCu_eq] at hs2
  have hpart_u : 1 / (u * (C - u)) = (1 / C) * (1 / u + 1 / (C - u)) := by
    field_simp [ne_of_gt hC_pos, ne_of_gt hu_pos, ne_of_gt hCu_pos]
  have hpart_1 : 1 / (u1 * (C - u1)) = (1 / C) * (1 / u1 + 1 / (C - u1)) := by
    field_simp [ne_of_gt hC_pos, ne_of_gt hu1, ne_of_gt (sub_pos.mpr hC1)]
  have hpart_2 : 1 / (u2 * (C - u2)) = (1 / C) * (1 / u2 + 1 / (C - u2)) := by
    field_simp [ne_of_gt hC_pos, ne_of_gt hu2, ne_of_gt (sub_pos.mpr hC2)]
  have hrhs :
      (1 - theta) / (u1 * (C - u1)) + theta / (u2 * (C - u2)) =
        (1 - theta) * (1 / (u1 * (C - u1))) + theta * (1 / (u2 * (C - u2))) := by
    ring
  rw [hpart_u, hrhs, hpart_1, hpart_2]
  have hsum : 1 / u + 1 / (C - u) ≤
      (1 - theta) * (1 / u1 + 1 / (C - u1)) + theta * (1 / u2 + 1 / (C - u2)) := by
    have heqR : (1 - theta) * (1 / u1 + 1 / (C - u1)) + theta * (1 / u2 + 1 / (C - u2)) =
        ((1 - theta) / u1 + theta / u2) + ((1 - theta) / (C - u1) + theta / (C - u2)) := by
      ring
    linarith
  have hCinv : 0 ≤ (1 : Real) / C := div_nonneg zero_le_one (le_of_lt hC_pos)
  have hmul := mul_le_mul_of_nonneg_left hsum hCinv
  have hlin :
      (1 / C) * ((1 - theta) * (1 / u1 + 1 / (C - u1)) + theta * (1 / u2 + 1 / (C - u2))) =
        (1 - theta) * ((1 / C) * (1 / u1 + 1 / (C - u1))) +
          theta * ((1 / C) * (1 / u2 + 1 / (C - u2))) := by
    ring
  linarith

/-- Strict rational lower bound on `log(7/3) = 2 * atanh(2/5)` via 12-term series. -/
def log73RatLo : Rat :=
  (List.range 12).foldl
    (fun acc k =>
      acc + ((2 * (2 ^ (2 * k + 1)) : Nat) : Rat) /
        ((((2 * k + 1) * (5 ^ (2 * k + 1)) : Nat) : Rat)))
    0

/-- Strict rational upper bound on `c_2(3/20) = log(17/3) = 2 * log 2 + 2 * atanh(5/29)`. -/
def c2Eta320RatUpper : Rat :=
  let log17_12 := (List.range 5).foldl
    (fun acc k =>
      acc + ((2 * (5 ^ (2 * k + 1)) : Nat) : Rat) /
        ((((2 * k + 1) * (29 ^ (2 * k + 1)) : Nat) : Rat)))
    0
  2 * log2RatHi + log17_12 +
    ((841 * (5 ^ 11) : Nat) : Rat) / ((4488 * (29 ^ 11) : Nat) : Rat)

/-- Exact 1-line 5-simplex Jacobian upper bound on `c_6(3/20) <= 1 / 109350`. -/
def c6Eta320RatUpper : Rat := 1 / 109350

/-- Per-cell exact rational upper bound for `c_3(3/20)` (4-vertex coordinate-convex interior bound
    plus exact polytope-area boundary bound). -/
def c3CellRatEta320 (M3 i j : Nat) : Rat :=
  let D3 := 120 * M3
  let I := 18 * M3 + 22 * i
  let B1 := I + 22
  let J := 18 * M3 + 22 * j
  let B2 := J + 22
  if j < i then 0
  else if I + 2 * J ≥ D3 then 0
  else if i < j ∧ B1 + 2 * B2 ≤ D3 then
    let numBase := ((121 * D3 : Nat) : Rat)
    numBase / ((I * J * (D3 - I - J) : Nat) : Rat) +
    numBase / ((B1 * J * (D3 - B1 - J) : Nat) : Rat) +
    numBase / ((I * B2 * (D3 - I - B2) : Nat) : Rat) +
    numBase / ((B1 * B2 * (D3 - B1 - B2) : Nat) : Rat)
  else
    let U := min B2 (51 * M3 - 11 * i)
    if U ≤ J then 0
    else
      let V := max J (D3 - (B1 + U))
      if i = j then
        ((D3 * (U - J) * (U - J) : Nat) : Rat) / ((2 * I * J * V : Nat) : Rat)
      else if B1 + 2 * J ≤ D3 then
        let twoAvgU := min (2 * B2) (102 * M3 - 22 * i - 11)
        ((11 * D3 * (twoAvgU - 2 * J) : Nat) : Rat) / ((I * J * V : Nat) : Rat)
      else
        ((22 * D3 * (U - J) : Nat) : Rat) / ((I * J * V : Nat) : Rat)

def c3Eta320RatUpper (M3 : Nat := 64) : Rat :=
  (List.range M3).foldl (fun acc1 i =>
    (List.range (3 * M3)).foldl (fun acc2 j => acc2 + c3CellRatEta320 M3 i j) acc1) 0

/-- Per-cell exact rational upper bound for `c_4(3/20)` (8-vertex coordinate-convex interior bound
    plus exact diagonal & corner-simplex volume cap). -/
def c4CellRatEta320 (M4 i j k : Nat) : Rat :=
  let D4 := 40 * M4
  let A1 := 6 * M4 + 4 * i
  let B1 := A1 + 4
  let A2 := 6 * M4 + 4 * j
  let B2 := A2 + 4
  let A3 := 6 * M4 + 4 * k
  let B3 := A3 + 4
  if k < j then 0
  else if A1 + A2 + 2 * A3 ≥ D4 then 0
  else if i < j ∧ j < k ∧ B1 + B2 + 2 * B3 ≤ D4 then
    let numBase := ((8 * D4 : Nat) : Rat)
    (List.range 8).foldl (fun acc m =>
      let u1 := if m % 2 = 0 then A1 else B1
      let u2 := if (m / 2) % 2 = 0 then A2 else B2
      let u3 := if (m / 4) % 2 = 0 then A3 else B3
      let u4 := D4 - u1 - u2 - u3
      acc + numBase / ((u1 * u2 * u3 * u4 : Nat) : Rat)) 0
  else
    let U3 := min B3 (14 * M4 - 2 * (i + j))
    if U3 ≤ A3 then 0
    else
      let V4 := max A3 (D4 - (B1 + B2 + U3))
      let den := A1 * A2 * A3 * V4
      let Del := D4 - A1 - A2 - 2 * A3
      if i = j ∧ j = k then
        let d := U3 - A3
        ((D4 * d * d * d : Nat) : Rat) / ((6 * den : Nat) : Rat)
      else if j = k then
        let d := U3 - A3
        ((2 * D4 * d * d : Nat) : Rat) / ((den : Nat) : Rat)
      else if i = j then
        let vol12Box := if B1 + B2 + 2 * A3 ≤ D4
          then 96 * (min B3 (14 * M4 - 2 * (i + j) - 2) - A3)
          else 96 * (U3 - A3)
        let vol12 := min vol12Box ((Del * Del * Del) / 2)
        ((D4 * vol12 : Nat) : Rat) / ((12 * den : Nat) : Rat)
      else
        let vol12Box := if B1 + B2 + 2 * A3 ≤ D4
          then 192 * (min B3 (14 * M4 - 2 * (i + j) - 2) - A3)
          else 192 * (U3 - A3)
        let vol12 := min vol12Box (Del * Del * Del)
        ((D4 * vol12 : Nat) : Rat) / ((12 * den : Nat) : Rat)

def c4Eta320RatUpper (M4 : Nat := 20) : Rat :=
  (List.range M4).foldl (fun acc1 i =>
    let D4 := 40 * M4
    let A1 := 6 * M4 + 4 * i
    (List.range (2 * M4)).foldl (fun acc2 j =>
      if j < i then acc2
      else if A1 + 3 * (6 * M4 + 4 * j) ≥ D4 then acc2
      else (List.range (3 * M4)).foldl (fun acc3 k => acc3 + c4CellRatEta320 M4 i j k) acc2
    ) acc1) 0

/-- Per-cell exact rational upper bound for `c_5(3/20)` (16-vertex interior bound + symmetric boundary). -/
def c5CellRatEta320 (M5 i1 i2 i3 i4 : Nat) : Rat :=
  let D5 := 40 * M5
  let A1 := 6 * M5 + 2 * i1
  let B1 := A1 + 2
  let A2 := 6 * M5 + 2 * i2
  let B2 := A2 + 2
  let A3 := 6 * M5 + 2 * i3
  let B3 := A3 + 2
  let A4 := 6 * M5 + 2 * i4
  let B4 := A4 + 2
  if i4 < i3 then 0
  else if A1 + A2 + A3 + 2 * A4 ≥ D5 then 0
  else
    let U4 := min B4 (11 * M5 - (i1 + i2 + i3))
    if U4 ≤ A4 then 0
    else if i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ B1 + B2 + B3 + 2 * B4 ≤ D5 then
      (List.range 16).foldl (fun acc m =>
        let u1 := if m % 2 = 0 then A1 else B1
        let u2 := if (m / 2) % 2 = 0 then A2 else B2
        let u3 := if (m / 4) % 2 = 0 then A3 else B3
        let u4 := if (m / 8) % 2 = 0 then A4 else B4
        let u5 := D5 - u1 - u2 - u3 - u4
        acc + ((D5 : Nat) : Rat) / ((u1 * u2 * u3 * u4 * u5 : Nat) : Rat)) 0
    else
      let mu24 : Nat :=
        if i1 = i2 ∧ i2 = i3 ∧ i3 = i4 then 1
        else if (i1 = i2 ∧ i2 = i3) ∨ (i2 = i3 ∧ i3 = i4) then 4
        else if i1 = i2 ∧ i3 = i4 then 6
        else if i1 = i2 ∨ i2 = i3 ∨ i3 = i4 then 12
        else 24
      let V5 := max A4 (D5 - (B1 + B2 + B3 + U4))
      ((D5 * (U4 - A4) * mu24 : Nat) : Rat) / ((3 * A1 * A2 * A3 * A4 * V5 : Nat) : Rat)

def c5Eta320RatUpper (M5 : Nat := 8) : Rat :=
  let D5 := 40 * M5
  (List.range M5).foldl (fun acc1 i1 =>
    let A1 := 6 * M5 + 2 * i1
    (List.range (3 * M5)).foldl (fun acc2 i2 =>
      if i2 < i1 then acc2
      else if A1 + 4 * (6 * M5 + 2 * i2) ≥ D5 then acc2
      else (List.range (5 * M5)).foldl (fun acc3 i3 =>
        if i3 < i2 then acc3
        else if A1 + (6 * M5 + 2 * i2) + 3 * (6 * M5 + 2 * i3) ≥ D5 then acc3
        else (List.range (7 * M5)).foldl (fun acc4 i4 => acc4 + c5CellRatEta320 M5 i1 i2 i3 i4) acc3
      ) acc2
    ) acc1) 0

/-- Certified zero-ODE rational lower bound on `K_{2, 3}^{crit}(3/20)`. -/
def k23Eta320RatCert (M5 M4 M3 : Nat) : Rat :=
  (4 * log73RatLo - 4 * (c4Eta320RatUpper M4 + c5Eta320RatUpper M5 + c6Eta320RatUpper)) /
    (c2Eta320RatUpper + c3Eta320RatUpper M3)

lemma c2Eta320RatUpper_pos : (0 : Rat) < c2Eta320RatUpper := by
  unfold c2Eta320RatUpper log2RatHi
  have hlo : (0 : Rat) < log2RatLo := log2RatLo_pos
  have hsum : (0 : Rat) ≤ (List.range 5).foldl
      (fun acc k =>
        acc + ((2 * (5 ^ (2 * k + 1)) : Nat) : Rat) /
          ((((2 * k + 1) * (29 ^ (2 * k + 1)) : Nat) : Rat))) 0 := by
    have hstep : ∀ (L : List Nat) (acc : Rat), 0 ≤ acc →
        0 ≤ L.foldl (fun a k =>
          a + ((2 * (5 ^ (2 * k + 1)) : Nat) : Rat) /
            ((((2 * k + 1) * (29 ^ (2 * k + 1)) : Nat) : Rat))) acc := by
      intro L; induction L with
      | nil => intro acc h; exact h
      | cons k tl ih =>
        intro acc h; apply ih
        have ht : (0 : Rat) ≤ ((2 * (5 ^ (2 * k + 1)) : Nat) : Rat) /
            ((((2 * k + 1) * (29 ^ (2 * k + 1)) : Nat) : Rat)) := by positivity
        linarith
    exact hstep (List.range 5) 0 (le_refl 0)
  have hr1 : (0 : Rat) ≤ (18 : Rat) / ((168 * (3 ^ 21) : Nat) : Rat) := by positivity
  have hr2 : (0 : Rat) ≤ ((841 * (5 ^ 11) : Nat) : Rat) / ((4488 * (29 ^ 11) : Nat) : Rat) := by
    positivity
  linarith

lemma c3CellRatEta320_nonneg (M3 i j : Nat) : (0 : Rat) ≤ c3CellRatEta320 M3 i j := by
  unfold c3CellRatEta320
  dsimp only []
  split_ifs <;> positivity

lemma c3Eta320RatUpper_nonneg (M3 : Nat) : (0 : Rat) ≤ c3Eta320RatUpper M3 := by
  unfold c3Eta320RatUpper
  have hinner : ∀ (L : List Nat) (i : Nat) (acc : Rat), 0 ≤ acc →
      0 ≤ L.foldl (fun a j => a + c3CellRatEta320 M3 i j) acc := by
    intro L i; induction L with
    | nil => intro acc h; exact h
    | cons j tl ih =>
      intro acc h; apply ih
      dsimp only []
      exact add_nonneg h (c3CellRatEta320_nonneg M3 i j)
  have houter : ∀ (L : List Nat) (acc : Rat), 0 ≤ acc →
      0 ≤ L.foldl (fun a i => (List.range (3 * M3)).foldl (fun b j => b + c3CellRatEta320 M3 i j) a) acc := by
    intro L; induction L with
    | nil => intro acc h; exact h
    | cons i tl ih =>
      intro acc h; exact ih _ (hinner (List.range (3 * M3)) i acc h)
  exact houter (List.range M3) 0 (le_refl 0)

theorem c23Eta320RatUpper_real_pos (M3 : Nat) :
    (0 : Real) < ((c2Eta320RatUpper + c3Eta320RatUpper M3 : Rat) : Real) := by
  have hpos : (0 : Rat) < c2Eta320RatUpper + c3Eta320RatUpper M3 :=
    add_pos_of_pos_of_nonneg c2Eta320RatUpper_pos (c3Eta320RatUpper_nonneg M3)
  exact_mod_cast hpos

/-! #### Pure-`Bool` (`Nat.ble` / `Nat.beq`) Balanced Binary-Tree Envelopes for `(8, 20, 64)` -/

def log73NatLo : Nat :=
  (List.range 12).foldl
    (fun acc k => acc + (2 * (2 ^ (2 * k + 1)) * certScale) / ((2 * k + 1) * (5 ^ (2 * k + 1)))) 0

def c2Eta320NatHi : Nat :=
  let log17_12Hi := (List.range 5).foldl
    (fun acc k => acc + ((2 * (5 ^ (2 * k + 1)) * certScale) / ((2 * k + 1) * (29 ^ (2 * k + 1))) + 1)) 0
  2 * log2NatHi + log17_12Hi + (((841 * (5 ^ 11)) * certScale) / (4488 * (29 ^ 11)) + 1)

def c6Eta320NatHi : Nat := certScale / 109350 + 1

def c3BoxBEta320_64 (i j : Nat) : Nat :=
  let D3 := 7680
  let I := 1152 + 22 * i
  let B1 := I + 22
  let J := 1152 + 22 * j
  let B2 := J + 22
  cond (Nat.ble i j)
    (cond (Nat.ble D3 (I + 2 * J)) 0
      (cond (and (Nat.ble (i + 1) j) (Nat.ble (B1 + 2 * B2) D3))
        (let numS := (121 * D3) * certScale
         (numS / (I * J * (D3 - I - J)) + 1) +
         (numS / (B1 * J * (D3 - B1 - J)) + 1) +
         (numS / (I * B2 * (D3 - I - B2)) + 1) +
         (numS / (B1 * B2 * (D3 - B1 - B2)) + 1))
        (let cap := 3264 - 11 * i
         let U := cond (Nat.ble B2 cap) B2 cap
         cond (Nat.ble U J) 0
           (let rem := D3 - (B1 + U)
            let V := cond (Nat.ble J rem) rem J
            cond (Nat.beq i j)
              (((D3 * (U - J) * (U - J)) * certScale) / (2 * I * J * V) + 1)
              (cond (Nat.ble (B1 + 2 * J) D3)
                (let c2 := 6528 - 22 * i - 11
                 let b22 := 2 * B2
                 let twoAvgU := cond (Nat.ble b22 c2) b22 c2
                 (((11 * D3 * (twoAvgU - 2 * J)) * certScale) / (I * J * V) + 1))
                (((22 * D3 * (U - J)) * certScale) / (I * J * V) + 1))))))
    0

def c3Eta320NatHi64 : Nat :=
  bTreeSum 6 (fun i => bTreeSum 8 (c3BoxBEta320_64 i) 0 192) 0 64

def c4BoxBEta320_20 (i j k : Nat) : Nat :=
  let D4 := 800
  let A1 := 120 + 4 * i
  let B1 := A1 + 4
  let A2 := 120 + 4 * j
  let B2 := A2 + 4
  let A3 := 120 + 4 * k
  let B3 := A3 + 4
  cond (Nat.ble j k)
    (cond (Nat.ble D4 (A1 + A2 + 2 * A3)) 0
      (cond (and (Nat.ble (i + 1) j) (and (Nat.ble (j + 1) k) (Nat.ble (B1 + B2 + 2 * B3) D4)))
        (let numS := (8 * D4) * certScale
         (List.range 8).foldl (fun acc m =>
           let u1 := cond (Nat.beq (m % 2) 0) A1 B1
           let u2 := cond (Nat.beq ((m / 2) % 2) 0) A2 B2
           let u3 := cond (Nat.beq ((m / 4) % 2) 0) A3 B3
           let u4 := D4 - u1 - u2 - u3
           acc + (numS / (u1 * u2 * u3 * u4) + 1)) 0)
        (let cap := 280 - 2 * (i + j)
         let U3 := cond (Nat.ble B3 cap) B3 cap
         cond (Nat.ble U3 A3) 0
           (let rem := D4 - (B1 + B2 + U3)
            let V4 := cond (Nat.ble A3 rem) rem A3
            let den := A1 * A2 * A3 * V4
            let Del := D4 - A1 - A2 - 2 * A3
            cond (and (Nat.beq i j) (Nat.beq j k))
              (let d := U3 - A3
               (((D4 * d * d * d) * certScale) / (6 * den) + 1))
              (cond (Nat.beq j k)
                (let d := U3 - A3
                 (((2 * D4 * d * d) * certScale) / den + 1))
                (cond (Nat.beq i j)
                  (let cMid := 280 - 2 * (i + j) - 2
                   let uMid := cond (Nat.ble B3 cMid) B3 cMid
                   let vBox := cond (Nat.ble (B1 + B2 + 2 * A3) D4) (96 * (uMid - A3)) (96 * (U3 - A3))
                   let vSimp := (Del * Del * Del) / 2
                   let vol12 := cond (Nat.ble vBox vSimp) vBox vSimp
                   (((D4 * vol12) * certScale) / (12 * den) + 1))
                  (let cMid := 280 - 2 * (i + j) - 2
                   let uMid := cond (Nat.ble B3 cMid) B3 cMid
                   let vBox := cond (Nat.ble (B1 + B2 + 2 * A3) D4) (192 * (uMid - A3)) (192 * (U3 - A3))
                   let vSimp := Del * Del * Del
                   let vol12 := cond (Nat.ble vBox vSimp) vBox vSimp
                   (((D4 * vol12) * certScale) / (12 * den) + 1))))))))
    0

def c4RowIJEta320_20 (i j : Nat) : Nat :=
  cond (Nat.ble i j)
    (cond (Nat.ble 800 ((120 + 4 * i) + 3 * (120 + 4 * j))) 0
      (bTreeSum 6 (c4BoxBEta320_20 i j) 0 60))
    0

def c4Eta320NatHi20 : Nat :=
  bTreeSum 5 (fun i => bTreeSum 6 (c4RowIJEta320_20 i) 0 40) 0 20

def c5Mu24B (i1 i2 i3 i4 : Nat) : Nat :=
  cond (and (Nat.beq i1 i2) (and (Nat.beq i2 i3) (Nat.beq i3 i4))) 1
    (cond (or (and (Nat.beq i1 i2) (Nat.beq i2 i3)) (and (Nat.beq i2 i3) (Nat.beq i3 i4))) 4
      (cond (and (Nat.beq i1 i2) (Nat.beq i3 i4)) 6
        (cond (or (Nat.beq i1 i2) (or (Nat.beq i2 i3) (Nat.beq i3 i4))) 12 24)))

def c5BoxBEta320_8 (i1 i2 i3 i4 : Nat) : Nat :=
  let D5 := 320
  let A1 := 48 + 2 * i1
  let B1 := A1 + 2
  let A2 := 48 + 2 * i2
  let B2 := A2 + 2
  let A3 := 48 + 2 * i3
  let B3 := A3 + 2
  let A4 := 48 + 2 * i4
  let B4 := A4 + 2
  cond (Nat.ble i3 i4)
    (cond (Nat.ble D5 (A1 + A2 + A3 + 2 * A4)) 0
      (let cap := 88 - (i1 + i2 + i3)
       let U4 := cond (Nat.ble B4 cap) B4 cap
       cond (Nat.ble U4 A4) 0
         (cond (and (Nat.ble (i1 + 1) i2)
                 (and (Nat.ble (i2 + 1) i3)
                   (and (Nat.ble (i3 + 1) i4) (Nat.ble (B1 + B2 + B3 + 2 * B4) D5))))
           (let numS := D5 * certScale
            (List.range 16).foldl (fun acc m =>
              let u1 := cond (Nat.beq (m % 2) 0) A1 B1
              let u2 := cond (Nat.beq ((m / 2) % 2) 0) A2 B2
              let u3 := cond (Nat.beq ((m / 4) % 2) 0) A3 B3
              let u4 := cond (Nat.beq ((m / 8) % 2) 0) A4 B4
              let u5 := D5 - u1 - u2 - u3 - u4
              acc + (numS / (u1 * u2 * u3 * u4 * u5) + 1)) 0)
           (let mu24 := c5Mu24B i1 i2 i3 i4
            let rem := D5 - (B1 + B2 + B3 + U4)
            let V5 := cond (Nat.ble A4 rem) rem A4
            (((D5 * (U4 - A4) * mu24) * certScale) / (3 * A1 * A2 * A3 * A4 * V5) + 1)))))
    0

def c5Row123Eta320_8 (i1 i2 i3 : Nat) : Nat :=
  cond (Nat.ble i2 i3)
    (cond (Nat.ble 320 ((48 + 2 * i1) + (48 + 2 * i2) + 3 * (48 + 2 * i3))) 0
      (bTreeSum 6 (c5BoxBEta320_8 i1 i2 i3) 0 56))
    0

def c5Row12Eta320_8 (i1 i2 : Nat) : Nat :=
  cond (Nat.ble i1 i2)
    (cond (Nat.ble 320 ((48 + 2 * i1) + 4 * (48 + 2 * i2))) 0
      (bTreeSum 6 (c5Row123Eta320_8 i1 i2) 0 40))
    0

def c5Eta320NatHi8 : Nat :=
  bTreeSum 3 (fun i1 => bTreeSum 5 (c5Row12Eta320_8 i1) 0 24) 0 8

theorem log73RatLo_ge_nat : ((log73NatLo : Nat) : Rat) / (certScale : Rat) ≤ log73RatLo := by
  unfold log73NatLo log73RatLo
  apply foldl_ge_nat_scale (List.range 12)
  · intro k _
    have hD : 0 < (2 * k + 1) * (5 ^ (2 * k + 1)) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by decide : 0 < 5))
    exact nat_floor_div_le_rat_div hD certScale_pos
  · norm_num

theorem c2Eta320RatUpper_le_nat :
    c2Eta320RatUpper ≤ ((c2Eta320NatHi : Nat) : Rat) / (certScale : Rat) := by
  unfold c2Eta320RatUpper c2Eta320NatHi
  dsimp only []
  have h2 : log2RatHi ≤ ((log2NatHi : Nat) : Rat) / (certScale : Rat) := log2RatHi_le_nat
  have h17 :
      (List.range 5).foldl
        (fun acc k =>
          acc + ((2 * (5 ^ (2 * k + 1)) : Nat) : Rat) /
            ((((2 * k + 1) * (29 ^ (2 * k + 1)) : Nat) : Rat))) 0 ≤
      (((List.range 5).foldl
        (fun acc k =>
          acc + ((2 * (5 ^ (2 * k + 1)) * certScale) / ((2 * k + 1) * (29 ^ (2 * k + 1))) + 1)) 0 : Nat) : Rat) /
        (certScale : Rat) := by
    apply foldl_le_nat_scale_gen (S := certScale) (List.range 5)
    · intro k _ accR accN hacc
      have hD : 0 < (2 * k + 1) * (29 ^ (2 * k + 1)) :=
        Nat.mul_pos (by omega) (Nat.pow_pos (by decide : 0 < 29))
      have ht := rat_div_le_nat_ceil_div (A := 2 * (5 ^ (2 * k + 1))) hD certScale_pos
      have hadd :
          (((accN + ((2 * (5 ^ (2 * k + 1)) * certScale) / ((2 * k + 1) * (29 ^ (2 * k + 1))) + 1) : Nat) : Rat)) /
            (certScale : Rat) =
          ((accN : Nat) : Rat) / (certScale : Rat) +
            ((((2 * (5 ^ (2 * k + 1)) * certScale) / ((2 * k + 1) * (29 ^ (2 * k + 1))) + 1 : Nat) : Rat)) /
              (certScale : Rat) := by
        push_cast; exact add_div _ _ _
      linarith
    · norm_num
  have hremD : 0 < 4488 * (29 ^ 11) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0 < 29))
  have hrem := rat_div_le_nat_ceil_div (A := 841 * (5 ^ 11)) hremD certScale_pos
  have hsplit :
      (((2 * log2NatHi +
          (List.range 5).foldl
            (fun acc k =>
              acc + ((2 * (5 ^ (2 * k + 1)) * certScale) / ((2 * k + 1) * (29 ^ (2 * k + 1))) + 1)) 0 +
          (((841 * (5 ^ 11)) * certScale) / (4488 * (29 ^ 11)) + 1) : Nat) : Rat)) / (certScale : Rat) =
        2 * (((log2NatHi : Nat) : Rat) / (certScale : Rat)) +
        (((List.range 5).foldl
            (fun acc k =>
              acc + ((2 * (5 ^ (2 * k + 1)) * certScale) / ((2 * k + 1) * (29 ^ (2 * k + 1))) + 1)) 0 : Nat) : Rat) /
          (certScale : Rat) +
        (((((841 * (5 ^ 11)) * certScale) / (4488 * (29 ^ 11)) + 1 : Nat) : Rat)) / (certScale : Rat) := by
    push_cast; ring
  linarith

theorem c6Eta320RatUpper_le_nat :
    c6Eta320RatUpper ≤ ((c6Eta320NatHi : Nat) : Rat) / (certScale : Rat) := by
  unfold c6Eta320RatUpper c6Eta320NatHi
  have h := rat_div_le_nat_ceil_div (A := 1) (D := 109350) (by decide) certScale_pos
  simpa using h

lemma cond_beq_eq_ite {α : Type} (x y : Nat) (t e : α) :
    cond (Nat.beq x y) t e = if x = y then t else e := by
  by_cases h : x = y
  · rw [beq_true_of_eq h]; simp [h]
  · rw [beq_false_of_ne h]; simp [h]

lemma rat_four_div_le_nat_ceil_sum {A D1 D2 D3 D4 S : Nat}
    (hd1 : 0 < D1) (hd2 : 0 < D2) (hd3 : 0 < D3) (hd4 : 0 < D4) (hS : 0 < S) :
    ((A : Nat) : Rat) / ((D1 : Nat) : Rat) +
      ((A : Nat) : Rat) / ((D2 : Nat) : Rat) +
      ((A : Nat) : Rat) / ((D3 : Nat) : Rat) +
      ((A : Nat) : Rat) / ((D4 : Nat) : Rat) ≤
      ((((A * S) / D1 + 1) + ((A * S) / D2 + 1) +
        ((A * S) / D3 + 1) + ((A * S) / D4 + 1) : Nat) : Rat) / ((S : Nat) : Rat) := by
  have h1 := rat_div_le_nat_ceil_div (A := A) hd1 hS
  have h2 := rat_div_le_nat_ceil_div (A := A) hd2 hS
  have h3 := rat_div_le_nat_ceil_div (A := A) hd3 hS
  have h4 := rat_div_le_nat_ceil_div (A := A) hd4 hS
  have hrhs :
      ((((A * S) / D1 + 1) + ((A * S) / D2 + 1) +
        ((A * S) / D3 + 1) + ((A * S) / D4 + 1) : Nat) : Rat) / ((S : Nat) : Rat) =
      (((A * S) / D1 + 1 : Nat) : Rat) / ((S : Nat) : Rat) +
      (((A * S) / D2 + 1 : Nat) : Rat) / ((S : Nat) : Rat) +
      (((A * S) / D3 + 1 : Nat) : Rat) / ((S : Nat) : Rat) +
      (((A * S) / D4 + 1 : Nat) : Rat) / ((S : Nat) : Rat) := by
    push_cast; ring
  rw [hrhs]
  linarith

lemma c3CellRatEta320_64_le_box (i j : Nat) (hi : i < 64) (hj : j < 192) :
    c3CellRatEta320 64 i j ≤ ((c3BoxBEta320_64 i j : Nat) : Rat) / (certScale : Rat) := by
  unfold c3CellRatEta320 c3BoxBEta320_64
  dsimp only []
  rw [cond_ble_eq_ite i j]
  by_cases hij : i ≤ j
  · have hnotlt : ¬ j < i := by omega
    rw [if_neg hnotlt, if_pos hij]
    rw [cond_ble_eq_ite 7680 ((1152 + 22 * i) + 2 * (1152 + 22 * j))]
    by_cases hg2 : (1152 + 22 * i) + 2 * (1152 + 22 * j) ≥ 7680
    · rw [if_pos hg2, if_pos hg2]; norm_num
    · rw [if_neg hg2, if_neg hg2]
      have hcond3 :
          cond (and (Nat.ble (i + 1) j) (Nat.ble ((1152 + 22 * i + 22) + 2 * (1152 + 22 * j + 22)) 7680)) =
            fun (t e : Nat) => if i < j ∧ (1152 + 22 * i + 22) + 2 * (1152 + 22 * j + 22) ≤ 7680 then t else e := by
        funext t e
        by_cases hc1 : i < j <;> by_cases hc2 : (1152 + 22 * i + 22) + 2 * (1152 + 22 * j + 22) ≤ 7680
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_true_of_le hc2]; simp [hc1, hc2]
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_false_of_not_le hc2]; simp [hc1, hc2]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [hc1]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [hc1]
      rw [congrFun (congrFun hcond3 _) _]
      by_cases hint : i < j ∧ (1152 + 22 * i + 22) + 2 * (1152 + 22 * j + 22) ≤ 7680
      · rw [if_pos hint, if_pos hint]
        let I := 1152 + 22 * i; let B1 := I + 22; let J := 1152 + 22 * j; let B2 := J + 22
        have hd1 : 0 < I * J * (7680 - I - J) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have hd2 : 0 < B1 * J * (7680 - B1 - J) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have hd3 : 0 < I * B2 * (7680 - I - B2) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have hd4 : 0 < B1 * B2 * (7680 - B1 - B2) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        exact rat_four_div_le_nat_ceil_sum (A := 121 * 7680) hd1 hd2 hd3 hd4 certScale_pos
      · rw [if_neg hint, if_neg hint, cond_ble_min]
        let I := 1152 + 22 * i; let B1 := I + 22; let J := 1152 + 22 * j; let B2 := J + 22
        let U := min B2 (120 * 64 / 120 * 51 - 11 * i)
        rw [cond_ble_eq_ite (min B2 (3264 - 11 * i)) J]
        have h3264 : 51 * 64 = 3264 := by norm_num
        have h7680 : 120 * 64 = 7680 := by norm_num
        have h1152 : 18 * 64 = 1152 := by norm_num
        have h6528 : 102 * 64 = 6528 := by norm_num
        by_cases hg3 : min B2 (3264 - 11 * i) ≤ J
        · simp only [h3264, h7680, h1152]
          rw [if_pos hg3, if_pos hg3]; norm_num
        · simp only [h3264, h7680, h1152, h6528]
          rw [if_neg hg3, if_neg hg3, cond_ble_max, cond_beq_eq_ite i j]
          let U' := min B2 (3264 - 11 * i)
          let V' := max J (7680 - (B1 + U'))
          have hJpos : 0 < J := by omega
          have hVpos : 0 < V' := lt_of_lt_of_le hJpos (Nat.le_max_left _ _)
          have hIJV : 0 < I * J * V' := Nat.mul_pos (Nat.mul_pos (by omega) hJpos) hVpos
          by_cases heq : i = j
          · rw [if_pos heq, if_pos heq]
            have h2IJV : 0 < 2 * I * J * V' := by
              have : 2 * I * J * V' = 2 * (I * J * V') := by ring
              rw [this]; exact Nat.mul_pos (by decide) hIJV
            exact rat_div_le_nat_ceil_div h2IJV certScale_pos
          · rw [if_neg heq, if_neg heq, cond_ble_eq_ite (B1 + 2 * J) 7680]
            by_cases hmid : B1 + 2 * J ≤ 7680
            · rw [if_pos hmid, if_pos hmid, cond_ble_min]
              exact rat_div_le_nat_ceil_div hIJV certScale_pos
            · rw [if_neg hmid, if_neg hmid]
              exact rat_div_le_nat_ceil_div hIJV certScale_pos
  · have hlt : j < i := by omega
    rw [if_pos hlt, if_neg hij]; norm_num

theorem c3Eta320RatUpper_64_le_nat :
    c3Eta320RatUpper 64 ≤ ((c3Eta320NatHi64 : Nat) : Rat) / (certScale : Rat) := by
  have hfoldEq :
      c3Eta320NatHi64 =
        (List.range 64).foldl (fun acc1 i =>
          (List.range 192).foldl (fun acc2 j => acc2 + c3BoxBEta320_64 i j) acc1) 0 := by
    unfold c3Eta320NatHi64
    rw [bTreeSum_zero_eq_foldl]
    apply foldl_congr_mem
    intro i _ acc1
    rw [bTreeSum_zero_eq_foldl, ← foldl_add_shift]
  rw [hfoldEq]
  unfold c3Eta320RatUpper
  apply foldl_le_nat_scale_gen (S := certScale) (List.range 64)
  · intro i hi acc1R acc1N hacc1
    apply foldl_le_nat_scale_gen (S := certScale) (List.range 192)
    · intro j hj acc2R acc2N hacc2
      have hcell := c3CellRatEta320_64_le_box i j (List.mem_range.mp hi) (List.mem_range.mp hj)
      have hadd :
          (((acc2N + c3BoxBEta320_64 i j : Nat) : Rat)) / (certScale : Rat) =
            ((acc2N : Nat) : Rat) / (certScale : Rat) +
              ((c3BoxBEta320_64 i j : Nat) : Rat) / (certScale : Rat) := by
        push_cast; exact add_div _ _ _
      linarith
    · exact hacc1
  · norm_num

lemma foldl_vertex_le_nat_scale (n num : Nat) (den : Nat → Nat)
    (hden : ∀ m ∈ List.range n, 0 < den m) :
    (List.range n).foldl (fun acc m => acc + ((num : Nat) : Rat) / ((den m : Nat) : Rat)) 0 ≤
      (((List.range n).foldl (fun acc m => acc + ((num * certScale) / den m + 1)) 0 : Nat) : Rat) /
        (certScale : Rat) := by
  apply foldl_le_nat_scale_gen (S := certScale) (List.range n)
  · intro m hm accR accN hacc
    have hc := rat_div_le_nat_ceil_div (A := num) (hden m hm) certScale_pos
    have hadd :
        (((accN + ((num * certScale) / den m + 1) : Nat) : Rat)) / (certScale : Rat) =
          ((accN : Nat) : Rat) / (certScale : Rat) +
            ((((num * certScale) / den m + 1 : Nat) : Rat)) / (certScale : Rat) := by
      push_cast; exact add_div _ _ _
    linarith
  · norm_num

lemma c4CellRatEta320_20_le_box (i j k : Nat) (hi : i < 20) (hj : j < 40) (hk : k < 60) :
    c4CellRatEta320 20 i j k ≤ ((c4BoxBEta320_20 i j k : Nat) : Rat) / (certScale : Rat) := by
  unfold c4CellRatEta320 c4BoxBEta320_20
  dsimp only []
  have h800 : 40 * 20 = 800 := by norm_num
  have h120 : 6 * 20 = 120 := by norm_num
  have h280 : 14 * 20 = 280 := by norm_num
  simp only [h800, h120, h280]
  rw [cond_ble_eq_ite j k]
  by_cases hjk : j ≤ k
  · have hnotlt : ¬ k < j := by omega
    rw [if_neg hnotlt, if_pos hjk]
    let A1 := 120 + 4 * i; let B1 := A1 + 4
    let A2 := 120 + 4 * j; let B2 := A2 + 4
    let A3 := 120 + 4 * k; let B3 := A3 + 4
    rw [cond_ble_eq_ite 800 (A1 + A2 + 2 * A3)]
    by_cases hg4 : A1 + A2 + 2 * A3 ≥ 800
    · rw [if_pos hg4, if_pos hg4]; norm_num
    · rw [if_neg hg4, if_neg hg4]
      have hcondInt :
          cond (and (Nat.ble (i + 1) j) (and (Nat.ble (j + 1) k) (Nat.ble (B1 + B2 + 2 * B3) 800))) =
            fun (t e : Nat) => if i < j ∧ j < k ∧ B1 + B2 + 2 * B3 ≤ 800 then t else e := by
        funext t e
        by_cases c1 : i < j <;> by_cases c2 : j < k <;> by_cases c3 : B1 + B2 + 2 * B3 ≤ 800
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_true_of_le (by omega : j + 1 ≤ k), ble_true_of_le c3]; simp [c1, c2, c3]
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_true_of_le (by omega : j + 1 ≤ k), ble_false_of_not_le c3]; simp [c1, c2, c3]
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_false_of_not_le (by omega : ¬ (j + 1 ≤ k))]; simp [c1, c2]
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_false_of_not_le (by omega : ¬ (j + 1 ≤ k))]; simp [c1, c2]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [c1]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [c1]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [c1]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [c1]
      rw [congrFun (congrFun hcondInt _) _]
      by_cases hint : i < j ∧ j < k ∧ B1 + B2 + 2 * B3 ≤ 800
      · rw [if_pos hint, if_pos hint]
        simp only [cond_beq_eq_ite]
        apply foldl_vertex_le_nat_scale 8 (8 * 800)
        intro m _
        have hu1 : (if m % 2 = 0 then A1 else B1) ≤ B1 := by
          split_ifs <;> dsimp [B1] <;> omega
        have hu2 : (if (m / 2) % 2 = 0 then A2 else B2) ≤ B2 := by
          split_ifs <;> dsimp [B2] <;> omega
        have hu3 : (if (m / 4) % 2 = 0 then A3 else B3) ≤ B3 := by
          split_ifs <;> dsimp [B3] <;> omega
        have hpos1 : 0 < (if m % 2 = 0 then A1 else B1) := by
          split_ifs <;> dsimp [A1, B1] <;> omega
        have hpos2 : 0 < (if (m / 2) % 2 = 0 then A2 else B2) := by
          split_ifs <;> dsimp [A2, B2] <;> omega
        have hpos3 : 0 < (if (m / 4) % 2 = 0 then A3 else B3) := by
          split_ifs <;> dsimp [A3, B3] <;> omega
        have hsum_lt :
            (if m % 2 = 0 then A1 else B1) + (if (m / 2) % 2 = 0 then A2 else B2) +
              (if (m / 4) % 2 = 0 then A3 else B3) < 800 := by
          calc (if m % 2 = 0 then A1 else B1) + (if (m / 2) % 2 = 0 then A2 else B2) +
                (if (m / 4) % 2 = 0 then A3 else B3)
              ≤ B1 + B2 + B3 := Nat.add_le_add (Nat.add_le_add hu1 hu2) hu3
            _ < 800 := by dsimp [B1, B2, B3, A1, A2, A3] at hint ⊢; omega
        have hpos4 : 0 < 800 - (if m % 2 = 0 then A1 else B1) - (if (m / 2) % 2 = 0 then A2 else B2) -
            (if (m / 4) % 2 = 0 then A3 else B3) := by
          rw [Nat.sub_sub, Nat.sub_sub]
          simp only [← Nat.add_assoc]
          exact Nat.sub_pos_of_lt hsum_lt
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hpos1 hpos2) hpos3) hpos4
      · rw [if_neg hint, if_neg hint, cond_ble_min]
        let U3 := min B3 (280 - 2 * (i + j))
        rw [cond_ble_eq_ite U3 A3]
        by_cases hg5 : U3 ≤ A3
        · rw [if_pos hg5, if_pos hg5]; norm_num
        · rw [if_neg hg5, if_neg hg5, cond_ble_max]
          let V4 := max A3 (800 - (B1 + B2 + U3))
          have hA3 : 0 < A3 := by dsimp [A3]; omega
          have hV4 : 0 < V4 := lt_of_lt_of_le hA3 (Nat.le_max_left _ _)
          have hden : 0 < A1 * A2 * A3 * V4 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by dsimp [A1]; omega) (by dsimp [A2]; omega)) hA3) hV4
          have h6den : 0 < 6 * (A1 * A2 * A3 * V4) := Nat.mul_pos (by decide) hden
          have h12den : 0 < 12 * (A1 * A2 * A3 * V4) := Nat.mul_pos (by decide) hden
          have hcondEq3 :
              cond (and (Nat.beq i j) (Nat.beq j k)) =
                fun (t e : Nat) => if i = j ∧ j = k then t else e := by
            funext t e
            by_cases e1 : i = j <;> by_cases e2 : j = k
            · rw [beq_true_of_eq e1, beq_true_of_eq e2]; simp [e1, e2]
            · rw [beq_true_of_eq e1, beq_false_of_ne e2]; simp [e1, e2]
            · rw [beq_false_of_ne e1]; simp [e1]
            · rw [beq_false_of_ne e1]; simp [e1]
          rw [congrFun (congrFun hcondEq3 _) _]
          by_cases he123 : i = j ∧ j = k
          · rw [if_pos he123, if_pos he123]
            exact rat_div_le_nat_ceil_div h6den certScale_pos
          · rw [if_neg he123, if_neg he123, cond_beq_eq_ite j k]
            by_cases he23 : j = k
            · rw [if_pos he23, if_pos he23]
              exact rat_div_le_nat_ceil_div hden certScale_pos
            · rw [if_neg he23, if_neg he23, cond_beq_eq_ite i j]
              simp only [cond_ble_min, cond_ble_eq_ite]
              by_cases he12 : i = j
              · rw [if_pos he12, if_pos he12]
                exact rat_div_le_nat_ceil_div h12den certScale_pos
              · rw [if_neg he12, if_neg he12]
                exact rat_div_le_nat_ceil_div h12den certScale_pos
  · have hlt : k < j := by omega
    rw [if_pos hlt, if_neg hjk]; norm_num

theorem c4Eta320RatUpper_20_le_nat :
    c4Eta320RatUpper 20 ≤ ((c4Eta320NatHi20 : Nat) : Rat) / (certScale : Rat) := by
  have hfoldEq :
      c4Eta320NatHi20 =
        (List.range 20).foldl (fun acc1 i =>
          (List.range 40).foldl (fun acc2 j =>
            if j < i then acc2
            else if (120 + 4 * i) + 3 * (120 + 4 * j) ≥ 800 then acc2
            else (List.range 60).foldl (fun acc3 k => acc3 + c4BoxBEta320_20 i j k) acc2
          ) acc1) 0 := by
    unfold c4Eta320NatHi20
    rw [bTreeSum_zero_eq_foldl]
    apply foldl_congr_mem
    intro i _ acc1
    rw [bTreeSum_zero_eq_foldl, ← foldl_add_shift]
    apply foldl_congr_mem
    intro j _ acc2
    unfold c4RowIJEta320_20
    rw [cond_ble_eq_ite i j]
    by_cases hij : i ≤ j
    · have hnotlt : ¬ j < i := by omega
      rw [if_pos hij, if_neg hnotlt, cond_ble_eq_ite 800 ((120 + 4 * i) + 3 * (120 + 4 * j))]
      by_cases hg2 : (120 + 4 * i) + 3 * (120 + 4 * j) ≥ 800
      · rw [if_pos hg2, if_pos hg2, Nat.add_zero]
      · rw [if_neg hg2, if_neg hg2, bTreeSum_zero_eq_foldl, ← foldl_add_shift]
    · have hlt : j < i := by omega
      rw [if_neg hij, if_pos hlt, Nat.add_zero]
  rw [hfoldEq]
  unfold c4Eta320RatUpper
  apply foldl_le_nat_scale_gen (S := certScale) (List.range 20)
  · intro i hi acc1R acc1N hacc1
    apply foldl_le_nat_scale_gen (S := certScale) (List.range 40)
    · intro j hj acc2R acc2N hacc2
      by_cases hjlt : j < i
      · rw [if_pos hjlt, if_pos hjlt]; exact hacc2
      · rw [if_neg hjlt, if_neg hjlt]
        have h800 : 40 * 20 = 800 := by norm_num
        have h120 : 6 * 20 = 120 := by norm_num
        simp only [h800, h120]
        by_cases hg2 : (120 + 4 * i) + 3 * (120 + 4 * j) ≥ 800
        · rw [if_pos hg2, if_pos hg2]; exact hacc2
        · rw [if_neg hg2, if_neg hg2]
          apply foldl_le_nat_scale_gen (S := certScale) (List.range 60)
          · intro k hk acc3R acc3N hacc3
            have hcell := c4CellRatEta320_20_le_box i j k
              (List.mem_range.mp hi) (List.mem_range.mp hj) (List.mem_range.mp hk)
            have hadd :
                (((acc3N + c4BoxBEta320_20 i j k : Nat) : Rat)) / (certScale : Rat) =
                  ((acc3N : Nat) : Rat) / (certScale : Rat) +
                    ((c4BoxBEta320_20 i j k : Nat) : Rat) / (certScale : Rat) := by
              push_cast; exact add_div _ _ _
            linarith
          · exact hacc2
    · exact hacc1
  · norm_num

lemma c5Mu24B_eq_ite (i1 i2 i3 i4 : Nat) :
    c5Mu24B i1 i2 i3 i4 =
      if i1 = i2 ∧ i2 = i3 ∧ i3 = i4 then 1
      else if (i1 = i2 ∧ i2 = i3) ∨ (i2 = i3 ∧ i3 = i4) then 4
      else if i1 = i2 ∧ i3 = i4 then 6
      else if i1 = i2 ∨ i2 = i3 ∨ i3 = i4 then 12
      else 24 := by
  unfold c5Mu24B
  by_cases e1 : i1 = i2 <;> by_cases e2 : i2 = i3 <;> by_cases e3 : i3 = i4
  · rw [beq_true_of_eq e1, beq_true_of_eq e2, beq_true_of_eq e3]
    dsimp [cond, and, or, Bool.and, Bool.or]; split_ifs <;> omega
  · rw [beq_true_of_eq e1, beq_true_of_eq e2, beq_false_of_ne e3]
    dsimp [cond, and, or, Bool.and, Bool.or]; split_ifs <;> omega
  · rw [beq_true_of_eq e1, beq_false_of_ne e2, beq_true_of_eq e3]
    dsimp [cond, and, or, Bool.and, Bool.or]; split_ifs <;> omega
  · rw [beq_true_of_eq e1, beq_false_of_ne e2, beq_false_of_ne e3]
    dsimp [cond, and, or, Bool.and, Bool.or]; split_ifs <;> omega
  · rw [beq_false_of_ne e1, beq_true_of_eq e2, beq_true_of_eq e3]
    dsimp [cond, and, or, Bool.and, Bool.or]; split_ifs <;> omega
  · rw [beq_false_of_ne e1, beq_true_of_eq e2, beq_false_of_ne e3]
    dsimp [cond, and, or, Bool.and, Bool.or]; split_ifs <;> omega
  · rw [beq_false_of_ne e1, beq_false_of_ne e2, beq_true_of_eq e3]
    dsimp [cond, and, or, Bool.and, Bool.or]; split_ifs <;> omega
  · rw [beq_false_of_ne e1, beq_false_of_ne e2, beq_false_of_ne e3]
    dsimp [cond, and, or, Bool.and, Bool.or]; split_ifs <;> omega

lemma c5CellRatEta320_8_le_box (i1 i2 i3 i4 : Nat)
    (h1 : i1 < 8) (h2 : i2 < 24) (h3 : i3 < 40) (h4 : i4 < 56) :
    c5CellRatEta320 8 i1 i2 i3 i4 ≤
      ((c5BoxBEta320_8 i1 i2 i3 i4 : Nat) : Rat) / (certScale : Rat) := by
  unfold c5CellRatEta320 c5BoxBEta320_8
  dsimp only []
  have h320 : 40 * 8 = 320 := by norm_num
  have h48 : 6 * 8 = 48 := by norm_num
  have h88 : 11 * 8 = 88 := by norm_num
  simp only [h320, h48, h88]
  rw [cond_ble_eq_ite i3 i4]
  by_cases h34 : i3 ≤ i4
  · have hnotlt : ¬ i4 < i3 := by omega
    rw [if_neg hnotlt, if_pos h34]
    let A1 := 48 + 2 * i1; let B1 := A1 + 2
    let A2 := 48 + 2 * i2; let B2 := A2 + 2
    let A3 := 48 + 2 * i3; let B3 := A3 + 2
    let A4 := 48 + 2 * i4; let B4 := A4 + 2
    rw [cond_ble_eq_ite 320 (A1 + A2 + A3 + 2 * A4)]
    by_cases hg5 : A1 + A2 + A3 + 2 * A4 ≥ 320
    · rw [if_pos hg5, if_pos hg5]; norm_num
    · rw [if_neg hg5, if_neg hg5, cond_ble_min]
      let U4 := min B4 (88 - (i1 + i2 + i3))
      rw [cond_ble_eq_ite U4 A4]
      by_cases hg6 : U4 ≤ A4
      · rw [if_pos hg6, if_pos hg6]; norm_num
      · rw [if_neg hg6, if_neg hg6]
        have hcondInt :
            cond (and (Nat.ble (i1 + 1) i2)
              (and (Nat.ble (i2 + 1) i3)
                (and (Nat.ble (i3 + 1) i4) (Nat.ble (B1 + B2 + B3 + 2 * B4) 320)))) =
              fun (t e : Nat) =>
                if i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ B1 + B2 + B3 + 2 * B4 ≤ 320 then t else e := by
          funext t e
          by_cases c1 : i1 < i2
          · rw [ble_true_of_le (by omega : i1 + 1 ≤ i2)]
            by_cases c2 : i2 < i3
            · rw [ble_true_of_le (by omega : i2 + 1 ≤ i3)]
              by_cases c3 : i3 < i4 <;> by_cases c4 : B1 + B2 + B3 + 2 * B4 ≤ 320
              · rw [ble_true_of_le (by omega : i3 + 1 ≤ i4), ble_true_of_le c4]; simp [c1, c2, c3, c4]
              · rw [ble_true_of_le (by omega : i3 + 1 ≤ i4), ble_false_of_not_le c4]; simp [c1, c2, c3, c4]
              · rw [ble_false_of_not_le (by omega : ¬ (i3 + 1 ≤ i4))]; simp [c1, c2, c3]
              · rw [ble_false_of_not_le (by omega : ¬ (i3 + 1 ≤ i4))]; simp [c1, c2, c3]
            · rw [ble_false_of_not_le (by omega : ¬ (i2 + 1 ≤ i3))]; simp [c1, c2]
          · rw [ble_false_of_not_le (by omega : ¬ (i1 + 1 ≤ i2))]; simp [c1]
        rw [congrFun (congrFun hcondInt _) _]
        by_cases hint : i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ B1 + B2 + B3 + 2 * B4 ≤ 320
        · rw [if_pos hint, if_pos hint]
          simp only [cond_beq_eq_ite]
          apply foldl_vertex_le_nat_scale 16 320
          intro m _
          have hu1 : (if m % 2 = 0 then A1 else B1) ≤ B1 := by
            split_ifs <;> dsimp [B1] <;> omega
          have hu2 : (if (m / 2) % 2 = 0 then A2 else B2) ≤ B2 := by
            split_ifs <;> dsimp [B2] <;> omega
          have hu3 : (if (m / 4) % 2 = 0 then A3 else B3) ≤ B3 := by
            split_ifs <;> dsimp [B3] <;> omega
          have hu4 : (if (m / 8) % 2 = 0 then A4 else B4) ≤ B4 := by
            split_ifs <;> dsimp [B4] <;> omega
          have hp1 : 0 < (if m % 2 = 0 then A1 else B1) := by
            split_ifs <;> dsimp [A1, B1] <;> omega
          have hp2 : 0 < (if (m / 2) % 2 = 0 then A2 else B2) := by
            split_ifs <;> dsimp [A2, B2] <;> omega
          have hp3 : 0 < (if (m / 4) % 2 = 0 then A3 else B3) := by
            split_ifs <;> dsimp [A3, B3] <;> omega
          have hp4 : 0 < (if (m / 8) % 2 = 0 then A4 else B4) := by
            split_ifs <;> dsimp [A4, B4] <;> omega
          have hsum_lt :
              (if m % 2 = 0 then A1 else B1) + (if (m / 2) % 2 = 0 then A2 else B2) +
                (if (m / 4) % 2 = 0 then A3 else B3) + (if (m / 8) % 2 = 0 then A4 else B4) < 320 := by
            calc (if m % 2 = 0 then A1 else B1) + (if (m / 2) % 2 = 0 then A2 else B2) +
                  (if (m / 4) % 2 = 0 then A3 else B3) + (if (m / 8) % 2 = 0 then A4 else B4)
                ≤ B1 + B2 + B3 + B4 :=
                  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu1 hu2) hu3) hu4
              _ < 320 := by dsimp [B1, B2, B3, B4, A1, A2, A3, A4] at hint ⊢; omega
          have hp5 : 0 < 320 - (if m % 2 = 0 then A1 else B1) - (if (m / 2) % 2 = 0 then A2 else B2) -
              (if (m / 4) % 2 = 0 then A3 else B3) - (if (m / 8) % 2 = 0 then A4 else B4) := by
            rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
            simp only [← Nat.add_assoc]
            exact Nat.sub_pos_of_lt hsum_lt
          exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1 hp2) hp3) hp4) hp5
        · rw [if_neg hint, if_neg hint, cond_ble_max, c5Mu24B_eq_ite]
          let V5 := max A4 (320 - (B1 + B2 + B3 + U4))
          have hA4 : 0 < A4 := by dsimp [A4]; omega
          have hV5 : 0 < V5 := lt_of_lt_of_le hA4 (Nat.le_max_left _ _)
          have hden5 : 0 < 3 * A1 * A2 * A3 * A4 * V5 := by
            have : 3 * A1 * A2 * A3 * A4 * V5 = 3 * (A1 * A2 * A3 * A4 * V5) := by ring
            rw [this]
            exact Nat.mul_pos (by decide)
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by dsimp [A1]; omega)
                (by dsimp [A2]; omega)) (by dsimp [A3]; omega)) hA4) hV5)
          exact rat_div_le_nat_ceil_div hden5 certScale_pos
  · have hlt : i4 < i3 := by omega
    rw [if_pos hlt, if_neg h34]; norm_num

theorem c5Eta320RatUpper_8_le_nat :
    c5Eta320RatUpper 8 ≤ ((c5Eta320NatHi8 : Nat) : Rat) / (certScale : Rat) := by
  have hfoldEq :
      c5Eta320NatHi8 =
        (List.range 8).foldl (fun acc1 i1 =>
          (List.range 24).foldl (fun acc2 i2 =>
            if i2 < i1 then acc2
            else if (48 + 2 * i1) + 4 * (48 + 2 * i2) ≥ 320 then acc2
            else (List.range 40).foldl (fun acc3 i3 =>
              if i3 < i2 then acc3
              else if (48 + 2 * i1) + (48 + 2 * i2) + 3 * (48 + 2 * i3) ≥ 320 then acc3
              else (List.range 56).foldl (fun acc4 i4 => acc4 + c5BoxBEta320_8 i1 i2 i3 i4) acc3
            ) acc2
          ) acc1) 0 := by
    unfold c5Eta320NatHi8
    rw [bTreeSum_zero_eq_foldl]
    apply foldl_congr_mem; intro i1 _ acc1
    rw [bTreeSum_zero_eq_foldl, ← foldl_add_shift]
    apply foldl_congr_mem; intro i2 _ acc2
    unfold c5Row12Eta320_8
    rw [cond_ble_eq_ite i1 i2]
    by_cases h12 : i1 ≤ i2
    · have hnot12 : ¬ i2 < i1 := by omega
      rw [if_pos h12, if_neg hnot12, cond_ble_eq_ite 320 ((48 + 2 * i1) + 4 * (48 + 2 * i2))]
      by_cases hg2 : (48 + 2 * i1) + 4 * (48 + 2 * i2) ≥ 320
      · rw [if_pos hg2, if_pos hg2, Nat.add_zero]
      · rw [if_neg hg2, if_neg hg2, bTreeSum_zero_eq_foldl, ← foldl_add_shift]
        apply foldl_congr_mem; intro i3 _ acc3
        unfold c5Row123Eta320_8
        rw [cond_ble_eq_ite i2 i3]
        by_cases h23 : i2 ≤ i3
        · have hnot23 : ¬ i3 < i2 := by omega
          rw [if_pos h23, if_neg hnot23,
              cond_ble_eq_ite 320 ((48 + 2 * i1) + (48 + 2 * i2) + 3 * (48 + 2 * i3))]
          by_cases hg3 : (48 + 2 * i1) + (48 + 2 * i2) + 3 * (48 + 2 * i3) ≥ 320
          · rw [if_pos hg3, if_pos hg3, Nat.add_zero]
          · rw [if_neg hg3, if_neg hg3, bTreeSum_zero_eq_foldl, ← foldl_add_shift]
        · have hlt23 : i3 < i2 := by omega
          rw [if_neg h23, if_pos hlt23, Nat.add_zero]
    · have hlt12 : i2 < i1 := by omega
      rw [if_neg h12, if_pos hlt12, Nat.add_zero]
  rw [hfoldEq]
  unfold c5Eta320RatUpper
  dsimp only []
  have h320 : 40 * 8 = 320 := by norm_num
  have h48 : 6 * 8 = 48 := by norm_num
  simp only [h320, h48]
  apply foldl_le_nat_scale_gen (S := certScale) (List.range 8)
  · intro i1 hi1 acc1R acc1N hacc1
    apply foldl_le_nat_scale_gen (S := certScale) (List.range 24)
    · intro i2 hi2 acc2R acc2N hacc2
      by_cases h12 : i2 < i1
      · rw [if_pos h12, if_pos h12]; exact hacc2
      · rw [if_neg h12, if_neg h12]
        by_cases hg2 : (48 + 2 * i1) + 4 * (48 + 2 * i2) ≥ 320
        · rw [if_pos hg2, if_pos hg2]; exact hacc2
        · rw [if_neg hg2, if_neg hg2]
          apply foldl_le_nat_scale_gen (S := certScale) (List.range 40)
          · intro i3 hi3 acc3R acc3N hacc3
            by_cases h23 : i3 < i2
            · rw [if_pos h23, if_pos h23]; exact hacc3
            · rw [if_neg h23, if_neg h23]
              by_cases hg3 : (48 + 2 * i1) + (48 + 2 * i2) + 3 * (48 + 2 * i3) ≥ 320
              · rw [if_pos hg3, if_pos hg3]; exact hacc3
              · rw [if_neg hg3, if_neg hg3]
                apply foldl_le_nat_scale_gen (S := certScale) (List.range 56)
                · intro i4 hi4 acc4R acc4N hacc4
                  have hcell := c5CellRatEta320_8_le_box i1 i2 i3 i4
                    (List.mem_range.mp hi1) (List.mem_range.mp hi2)
                    (List.mem_range.mp hi3) (List.mem_range.mp hi4)
                  have hadd :
                      (((acc4N + c5BoxBEta320_8 i1 i2 i3 i4 : Nat) : Rat)) / (certScale : Rat) =
                        ((acc4N : Nat) : Rat) / (certScale : Rat) +
                          ((c5BoxBEta320_8 i1 i2 i3 i4 : Nat) : Rat) / (certScale : Rat) := by
                    push_cast; exact add_div _ _ _
                  linarith
                · exact hacc3
          · exact hacc2
    · exact hacc1
  · norm_num

set_option maxHeartbeats 8000000 in
theorem nat_cert_margin_10807_eta320 :
    4 * (c4Eta320NatHi20 + c5Eta320NatHi8 + c6Eta320NatHi) < 4 * log73NatLo ∧
    0 < c2Eta320NatHi + c3Eta320NatHi64 ∧
    10807 * (c2Eta320NatHi + c3Eta320NatHi64) <
      10000 * (4 * log73NatLo - 4 * (c4Eta320NatHi20 + c5Eta320NatHi8 + c6Eta320NatHi)) := by
  decide

/-- Pure-kernel verified high-margin rational lower bound at `η = 3 / 20`:
    `(10807 / 10000 : Rat) < k23Eta320RatCert 8 20 64` (`+8.07%` spare margin, zero `native_decide`). -/
theorem ten_thousand_807_lt_k23Eta320RatCert :
    (10807 / 10000 : Rat) < k23Eta320RatCert 8 20 64 := by
  unfold k23Eta320RatCert
  obtain ⟨hnum_lt, _, hmargin⟩ := nat_cert_margin_10807_eta320
  have hlog := log73RatLo_ge_nat
  have hc2 := c2Eta320RatUpper_le_nat
  have hc3 := c3Eta320RatUpper_64_le_nat
  have hc4 := c4Eta320RatUpper_20_le_nat
  have hc5 := c5Eta320RatUpper_8_le_nat
  have hc6 := c6Eta320RatUpper_le_nat
  have hden_pos : (0 : Rat) < c2Eta320RatUpper + c3Eta320RatUpper 64 :=
    add_pos_of_pos_of_nonneg c2Eta320RatUpper_pos (c3Eta320RatUpper_nonneg 64)
  have hnum_ge :
      (((4 * log73NatLo - 4 * (c4Eta320NatHi20 + c5Eta320NatHi8 + c6Eta320NatHi) : Nat) : Rat)) /
          (certScale : Rat) ≤
        4 * log73RatLo - 4 * (c4Eta320RatUpper 20 + c5Eta320RatUpper 8 + c6Eta320RatUpper) := by
    rw [Nat.cast_sub (le_of_lt hnum_lt)]
    have hsplit :
        (((4 * log73NatLo : Nat) : Rat) -
          ((4 * (c4Eta320NatHi20 + c5Eta320NatHi8 + c6Eta320NatHi) : Nat) : Rat)) / (certScale : Rat) =
          4 * (((log73NatLo : Nat) : Rat) / (certScale : Rat)) -
            4 * (((c4Eta320NatHi20 : Nat) : Rat) / (certScale : Rat) +
                 ((c5Eta320NatHi8 : Nat) : Rat) / (certScale : Rat) +
                 ((c6Eta320NatHi : Nat) : Rat) / (certScale : Rat)) := by
      push_cast; ring
    rw [hsplit]
    linarith
  have hden_le :
      c2Eta320RatUpper + c3Eta320RatUpper 64 ≤
        (((c2Eta320NatHi + c3Eta320NatHi64 : Nat) : Rat)) / (certScale : Rat) := by
    have hsplit :
        (((c2Eta320NatHi + c3Eta320NatHi64 : Nat) : Rat)) / (certScale : Rat) =
          ((c2Eta320NatHi : Nat) : Rat) / (certScale : Rat) +
            ((c3Eta320NatHi64 : Nat) : Rat) / (certScale : Rat) := by
      push_cast; exact add_div _ _ _
    linarith
  have hmarginQ :
      (10807 : Rat) * (((c2Eta320NatHi + c3Eta320NatHi64 : Nat) : Rat)) <
        (10000 : Rat) *
          (((4 * log73NatLo - 4 * (c4Eta320NatHi20 + c5Eta320NatHi8 + c6Eta320NatHi) : Nat) : Rat)) := by
    exact_mod_cast hmargin
  have hS_pos : (0 : Rat) < (certScale : Rat) := certScale_rat_pos
  have hmargin_scaled :
      (10807 : Rat) * (c2Eta320RatUpper + c3Eta320RatUpper 64) <
        (10000 : Rat) *
          (4 * log73RatLo - 4 * (c4Eta320RatUpper 20 + c5Eta320RatUpper 8 + c6Eta320RatUpper)) := by
    have h1 : (10807 : Rat) * (c2Eta320RatUpper + c3Eta320RatUpper 64) ≤
        (10807 : Rat) * ((((c2Eta320NatHi + c3Eta320NatHi64 : Nat) : Rat)) / (certScale : Rat)) := by
      linarith
    have hdiv :
        (10807 : Rat) * (((c2Eta320NatHi + c3Eta320NatHi64 : Nat) : Rat)) / (certScale : Rat) <
          (10000 : Rat) *
            (((4 * log73NatLo - 4 * (c4Eta320NatHi20 + c5Eta320NatHi8 + c6Eta320NatHi) : Nat) : Rat)) /
            (certScale : Rat) :=
      div_lt_div_of_pos_right hmarginQ hS_pos
    have eqL :
        (10807 : Rat) * ((((c2Eta320NatHi + c3Eta320NatHi64 : Nat) : Rat)) / (certScale : Rat)) =
          (10807 : Rat) * (((c2Eta320NatHi + c3Eta320NatHi64 : Nat) : Rat)) / (certScale : Rat) := by
      ring
    have eqR :
        (10000 : Rat) *
          ((((4 * log73NatLo - 4 * (c4Eta320NatHi20 + c5Eta320NatHi8 + c6Eta320NatHi) : Nat) : Rat)) /
            (certScale : Rat)) =
          (10000 : Rat) *
            (((4 * log73NatLo - 4 * (c4Eta320NatHi20 + c5Eta320NatHi8 + c6Eta320NatHi) : Nat) : Rat)) /
            (certScale : Rat) := by
      ring
    linarith
  rw [div_lt_div_iff₀ (by norm_num : (0 : Rat) < 10000) hden_pos]
  linarith

/-- Pure-kernel verified strict inequality `(10800 / 10000 : Rat) < k23Eta320RatCert 8 20 64`. -/
theorem ten_thousand_800_lt_k23Eta320RatCert :
    (10800 / 10000 : Rat) < k23Eta320RatCert 8 20 64 :=
  lt_trans (by norm_num : (10800 / 10000 : Rat) < 10807 / 10000)
    ten_thousand_807_lt_k23Eta320RatCert

/-! ### Part 3: Unexpanded-Character Sparse Farey Single-Row Operator-Norm Floor -/

/-- Single-row Euclidean operator-norm floor (`Paper 7` Theorem 1.5(i)):
    For any unit-modulus additive sampling matrix `(Are r n, Aim r n)` (`Are^2 + Aim^2 = 1`)
    with at least one row `r₀ ∈ Rwin`, testing on the conjugate wave `c_n = (Are r₀ n, Aim r₀ n)`
    gives `‖c‖_2^2 = N` and `‖A c‖_2^2 ≥ N^2 = N * ‖c‖_2^2`. -/
theorem sparse_farey_single_row_norm_floor
    {ρ ν : Type*} (Rwin : Finset ρ) (SN : Finset ν)
    (Are Aim : ρ → ν → Real)
    (hunit : ∀ r ∈ Rwin, ∀ n ∈ SN, (Are r n) ^ 2 + (Aim r n) ^ 2 = 1)
    {r0 : ρ} (hr0 : r0 ∈ Rwin) :
    (∑ n ∈ SN, ((Are r0 n) ^ 2 + (Aim r0 n) ^ 2)) = (SN.card : Real) ∧
    (SN.card : Real) * (∑ n ∈ SN, ((Are r0 n) ^ 2 + (Aim r0 n) ^ 2)) ≤
      ∑ r ∈ Rwin,
        ((∑ n ∈ SN, (Are r n * Are r0 n + Aim r n * Aim r0 n)) ^ 2 +
         (∑ n ∈ SN, (Aim r n * Are r0 n - Are r n * Aim r0 n)) ^ 2) := by
  have hnorm : (∑ n ∈ SN, ((Are r0 n) ^ 2 + (Aim r0 n) ^ 2)) = (SN.card : Real) := by
    have h1 : ∀ n ∈ SN, (Are r0 n) ^ 2 + (Aim r0 n) ^ 2 = 1 := hunit r0 hr0
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine ⟨hnorm, ?_⟩
  rw [hnorm]
  let f : ρ → Real := fun r =>
    (∑ n ∈ SN, (Are r n * Are r0 n + Aim r n * Aim r0 n)) ^ 2 +
    (∑ n ∈ SN, (Aim r n * Are r0 n - Are r n * Aim r0 n)) ^ 2
  have hf_nn : ∀ r ∈ Rwin, 0 ≤ f r := fun r _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsingle : f r0 ≤ ∑ r ∈ Rwin, f r := Finset.single_le_sum hf_nn hr0
  have hfr0 : f r0 = (SN.card : Real) * (SN.card : Real) := by
    dsimp [f]
    have hre : (∑ n ∈ SN, (Are r0 n * Are r0 n + Aim r0 n * Aim r0 n)) = (SN.card : Real) := by
      have hsq : ∀ n ∈ SN, Are r0 n * Are r0 n + Aim r0 n * Aim r0 n =
          (Are r0 n) ^ 2 + (Aim r0 n) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hsq, hnorm]
    have him : (∑ n ∈ SN, (Aim r0 n * Are r0 n - Are r0 n * Aim r0 n)) = 0 := by
      apply Finset.sum_eq_zero; intro n _; ring
    rw [hre, him]; ring
  linarith

/-! ### Part 4: Unconditional Roughness-Free Skew Zero-Cone & Sub-`U` Dichotomy -/

/-- General evaluation of `muIIUV U V (m' * q)` without any roughness hypothesis on `m'`:
    For every `1 < m' ≤ V < Y < q` (`q` prime), `muIIUV U V (m' * q) = if U < m' then -μ(m') else 0`. -/
theorem muIIUV_roughness_free_skew {U V Y m' q : Nat}
    (_hU : 1 ≤ U) (hm'1 : 1 < m')
    (hV : m' ≤ V) (hVY : V < Y) (hq : Nat.Prime q) (hYq : Y < q) :
    muIIUV U V (m' * q) = if U < m' then - moebius m' else 0 := by
  have hm'0 : 0 < m' := by omega
  have hm'q : m' < q := by omega
  unfold muIIUV
  have hrestrict :
      ∑ u ∈ (m' * q).divisors.filter (fun u => U < u),
        ∑ v ∈ ((m' * q) / u).divisors.filter (fun v => V < v), (moebius u) * (moebius v) =
      ∑ u ∈ m'.divisors.filter (fun u => U < u),
        ∑ v ∈ ((m' * q) / u).divisors.filter (fun v => V < v), (moebius u) * (moebius v) := by
    symm
    apply Finset.sum_subset
    · intro u hu
      simp only [Finset.mem_filter, Nat.mem_divisors] at hu ⊢
      exact ⟨⟨dvd_mul_of_dvd_left hu.1.1 q, (Nat.mul_pos hm'0 hq.pos).ne'⟩, hu.2⟩
    · intro u hu hnot
      simp only [Finset.mem_filter, Nat.mem_divisors] at hu hnot
      have hqu : q ∣ u := by
        by_contra hnq
        have hcop : Nat.Coprime u q := (hq.coprime_iff_not_dvd.mpr hnq).symm
        exact hnot ⟨⟨hcop.dvd_of_dvd_mul_right hu.1.1, hm'0.ne'⟩, hu.2⟩
      obtain ⟨c, hc⟩ := hu.1.1
      obtain ⟨du, rfl⟩ := hqu
      have hupos : 0 < q * du := Nat.pos_of_dvd_of_pos ⟨c, hc⟩ (Nat.mul_pos hm'0 hq.pos)
      have hquot_eq : (m' * q) / (q * du) = c := by
        rw [hc]; exact Nat.mul_div_cancel_left c hupos
      have hc_dvd_m' : c ∣ m' := by
        refine ⟨du, ?_⟩
        have h1 : m' * q = (c * du) * q := by linarith
        exact Nat.eq_of_mul_eq_mul_right hq.pos h1
      have hc_le_V : c ≤ V := le_trans (Nat.le_of_dvd hm'0 hc_dvd_m') hV
      rw [hquot_eq]
      apply Finset.sum_eq_zero
      intro v hv
      simp only [Finset.mem_filter, Nat.mem_divisors] at hv
      have hv_le_c : v ≤ c := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hc_dvd_m' hm'0) hv.1.1
      omega
  rw [hrestrict]
  have hinner : ∀ u ∈ m'.divisors.filter (fun u => U < u),
      (∑ v ∈ ((m' * q) / u).divisors.filter (fun v => V < v), (moebius u) * (moebius v)) =
      if u = m' then - moebius m' else 0 := by
    intro u hu
    simp only [Finset.mem_filter, Nat.mem_divisors] at hu
    obtain ⟨k, hk⟩ := hu.1.1
    have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hm'0
    have hk_pos : 0 < k := by
      by_contra hk0; push_neg at hk0; interval_cases k; simp at hk; omega
    have hk_dvd : k ∣ m' := ⟨u, by linarith⟩
    have hk_le_V : k ≤ V := le_trans (Nat.le_of_dvd hm'0 hk_dvd) hV
    have hquot : (m' * q) / u = k * q := by
      have hmq : m' * q = u * (k * q) := by rw [hk, Nat.mul_assoc]
      rw [hmq, Nat.mul_div_cancel_left _ hu_pos]
    rw [hquot, divisors_mul_prime_filter_gt hk_pos hk_le_V hVY hq hYq]
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h)]
    have hv_congr : ∑ dv ∈ k.divisors, (moebius u) * (moebius (dv * q)) =
        -(moebius u) * (∑ dv ∈ k.divisors, moebius dv) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro dv hdv
      have hdv_m' : dv ∣ m' := dvd_trans (Nat.mem_divisors.mp hdv).1 hk_dvd
      rw [moebius_mul_prime_of_dvd_lt hm'0 hdv_m' hq hm'q]
      ring
    rw [hv_congr, sum_moebius_divisors k]
    by_cases hkeq : k = 1
    · subst hkeq; simp at hk; subst hk; simp
    · have hune : u ≠ m' := by
        intro hueq; subst hueq
        have : u * 1 = u * k := by linarith
        exact hkeq (Nat.eq_of_mul_eq_mul_left hu_pos this).symm
      rw [if_neg hkeq, if_neg hune]; ring
  rw [Finset.sum_congr rfl hinner,
      Finset.sum_ite_eq' (m'.divisors.filter (fun u => U < u)) m' (fun _ => -moebius m')]
  by_cases hUm : U < m'
  · have hm'_mem : m' ∈ m'.divisors.filter (fun u => U < u) := by
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨dvd_refl m', hm'0.ne'⟩, hUm⟩
    rw [if_pos hm'_mem, if_pos hUm]
  · have hm'_nmem : m' ∉ m'.divisors.filter (fun u => U < u) := by
      simp only [Finset.mem_filter, Nat.mem_divisors]
      intro h; exact hUm h.2
    rw [if_neg hm'_nmem, if_neg hUm]

/-- Unconditional Roughness-Free Skew Dichotomy Theorem (`Paper 7` Theorem 1.4(iv)(d)):
    For EVERY non-prime-power integer `m' ∈ [2, V]` (requiring neither `U < m'.minFac` nor
    `Squarefree m'`) and EVERY prime `q > Y > V`,
      `K_UV U V Y (m' * q) = if m' ≤ U then -(moebius m' : Real) * log(m' * q) else 0`. -/
theorem K_UV_roughness_free_skew_dichotomy {U V Y m' q : Nat}
    (hU : 1 ≤ U) (hm'1 : 1 < m') (hnotpp : ¬ IsPrimePow m')
    (hV : m' ≤ V) (hVY : V < Y) (hq : Nat.Prime q) (hYq : Y < q) :
    K_UV U V Y (m' * q) =
      if m' ≤ U then -(moebius m' : Real) * Real.log ((m' * q : Nat) : Real) else 0 := by
  have hvon := sum_moebius_mul_log_eq_zero_of_not_isPrimePow hnotpp
  unfold K_UV
  rw [muIIUV_roughness_free_skew hU hm'1 hV hVY hq hYq,
      superYProperSum_universal_zero_cone hm'1 hV hVY hq hYq hvon]
  by_cases hle : m' ≤ U
  · have hnotgt : ¬ (U < m') := by omega
    rw [if_neg hnotgt, if_pos hle]
    push_cast; ring
  · have hgt : U < m' := by omega
    rw [if_pos hgt, if_neg hle]
    push_cast; ring

/-- Roughness-Free Skew Zero-Cone Corollary (`U < m' ≤ V`, zero `minFac` or `Squarefree` hypothesis). -/
theorem K_UV_roughness_free_zero_cone {U V Y m' q : Nat}
    (hU : 1 ≤ U) (hUm' : U < m') (hnotpp : ¬ IsPrimePow m')
    (hV : m' ≤ V) (hVY : V < Y) (hq : Nat.Prime q) (hYq : Y < q) :
    K_UV U V Y (m' * q) = 0 := by
  rw [K_UV_roughness_free_skew_dichotomy hU (by omega : 1 < m') hnotpp hV hVY hq hYq,
      if_neg (by omega : ¬ (m' ≤ U))]

end GoldbachZfcReduction
