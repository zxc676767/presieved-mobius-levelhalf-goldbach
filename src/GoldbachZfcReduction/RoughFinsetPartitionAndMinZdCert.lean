/-
Module 18: Concrete Rough Finset Partition, Omega <= 5 Empty-Tail Theorem,
Minor-Arc Fejer-Tube Cauchy-Schwarz Floor, and 3-Interval Real Min-ZD Certificate
Formalizes in the Lean 4 + Mathlib4 kernel:
  1. Exact prime-factor power bound `z ^ Omega(n) <= n` for `z <= minFac n` (`n != 0`),
     the `Omega(n) >= 1` and `Omega(n) <= 5` empty-tail theorem under `twoN <= z ^ 6`,
     computable sixth-root ceiling `ceilSixthRoot m = ceil(m^{1/6})`, and the exact
     3-way disjoint `Finset` partition
       `siftedRoughSet = roughPrimeGoldbachSet ⊔ omega23RoughSet ⊔ omega45RoughSet`
     bridging sifted counts directly to `∃ p1 p2, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N`.
  2. Structural positivity `(0 : Rat) < c2RatUpper + c3RatUpper M3` for every grid size `M3`.
  3. Discrete Cauchy-Schwarz & Fubini Fejer-tube triangle-inequality floor on minor arcs,
     plus Farey bounded-overlap AM-GM quadratic form bound.
  4. Exact Pell-bracket rational certificate `97 / 504 < 32593 / 169344 < 7 / 36`
     (`168^2 = 28224`, `56449^2 - 336^2 * 28225 = 1`) and uniform real-valued 3-interval
     (`sigma in [1/2, 3/4] ∪ (3/4, 11/14] ∪ (11/14, 1)`) `Min-ZD` peak-shaving theorem.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import GoldbachZfcReduction.SimplexCertificate

open scoped BigOperators

namespace GoldbachZfcReduction

/-! ### Part 1: `minFac` Power Bound, Computable `ceilSixthRoot`, and Concrete Rough `Finset` Partition -/

lemma dvd_list_prod_of_mem {x : Nat} {L : List Nat} (hx : x ∈ L) : x ∣ L.prod := by
  induction L with
  | nil => simp at hx
  | cons a tl ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact dvd_mul_right x tl.prod
    · exact dvd_mul_of_dvd_right (ih htl) a

lemma list_pow_length_le_prod {z : Nat} {L : List Nat} (h : ∀ x ∈ L, z ≤ x) :
    z ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (z ^ tl.length) z, List.prod_cons]
    exact Nat.mul_le_mul (h a (List.mem_cons_self a tl))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- If `n ≠ 0` and `z ≤ n.minFac`, then `z ^ Ω(n) ≤ n`. -/
theorem pow_cardFactors_le_of_le_minFac {z n : Nat} (hn : n ≠ 0) (hz : z ≤ n.minFac) :
    z ^ ArithmeticFunction.cardFactors n ≤ n := by
  rw [ArithmeticFunction.cardFactors_apply]
  have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList hn
  have hle : z ^ n.primeFactorsList.length ≤ n.primeFactorsList.prod := by
    apply list_pow_length_le_prod
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp
    have hdvd : p ∣ n := by
      rw [← hprod]
      exact dvd_list_prod_of_mem hp
    exact le_trans hz (Nat.minFac_le_of_dvd hprime.two_le hdvd)
  omega

/-- Exact prime-factor power bound `n.minFac ^ Ω(n) ≤ n` for all `n ≠ 0`. -/
theorem minFac_pow_cardFactors_le {n : Nat} (hn : n ≠ 0) :
    n.minFac ^ ArithmeticFunction.cardFactors n ≤ n :=
  pow_cardFactors_le_of_le_minFac hn (le_refl _)

/-- Every integer `n > 1` has `1 ≤ Ω(n)`. -/
theorem one_le_cardFactors_of_one_lt {n : Nat} (hn : 1 < n) :
    1 ≤ ArithmeticFunction.cardFactors n := by
  rw [ArithmeticFunction.cardFactors_apply]
  by_contra hlt
  have hlen0 : n.primeFactorsList.length = 0 := by omega
  have hnil : n.primeFactorsList = [] := List.length_eq_zero.mp hlen0
  rcases (Nat.primeFactorsList_eq_nil n).mp hnil with rfl | rfl <;> omega

/-- Empty `Ω ≥ 6` tail theorem: for `1 < n < twoN` with `2 ≤ z ≤ n.minFac` and `twoN ≤ z ^ 6`,
    necessarily `Ω(n) ≤ 5`. -/
theorem cardFactors_le_five_of_sixth_pow_ge {z n twoN : Nat}
    (_hn1 : 1 < n) (hnt : n < twoN) (hz2 : 2 ≤ z) (hz : z ≤ n.minFac) (h6 : twoN ≤ z ^ 6) :
    ArithmeticFunction.cardFactors n ≤ 5 := by
  have hn0 : n ≠ 0 := by omega
  have hpow : z ^ ArithmeticFunction.cardFactors n ≤ n := pow_cardFactors_le_of_le_minFac hn0 hz
  have hlt6 : z ^ ArithmeticFunction.cardFactors n < z ^ 6 := lt_of_le_of_lt hpow (lt_of_lt_of_le hnt h6)
  by_contra hgt
  have hge6 : 6 ≤ ArithmeticFunction.cardFactors n := by omega
  have hge_pow : z ^ 6 ≤ z ^ ArithmeticFunction.cardFactors n :=
    Nat.pow_le_pow_right (by omega : 0 < z) hge6
  omega

lemma exists_le_pow_six (m : Nat) : ∃ z : Nat, m ≤ z ^ 6 := by
  refine ⟨m + 1, ?_⟩
  have h1 : m + 1 = (m + 1) ^ 1 := (Nat.pow_one (m + 1)).symm
  have h2 : (m + 1) ^ 1 ≤ (m + 1) ^ 6 :=
    Nat.pow_le_pow_right (Nat.succ_pos m) (by decide : 1 ≤ 6)
  omega

/-- Computable integer ceiling `⌈m^{1/6}⌉`, defined as the least `z : Nat` with `m ≤ z ^ 6`. -/
def ceilSixthRoot (m : Nat) : Nat :=
  Nat.find (exists_le_pow_six m)

theorem le_ceilSixthRoot_pow_six (m : Nat) : m ≤ (ceilSixthRoot m) ^ 6 :=
  Nat.find_spec (exists_le_pow_six m)

theorem pow_six_lt_of_lt_ceilSixthRoot {m z : Nat} (hz : z < ceilSixthRoot m) : z ^ 6 < m :=
  Nat.lt_of_not_le (Nat.find_min (exists_le_pow_six m) hz)

theorem two_le_ceilSixthRoot {m : Nat} (hm : 2 ≤ m) : 2 ≤ ceilSixthRoot m := by
  have hspec : m ≤ (ceilSixthRoot m) ^ 6 := le_ceilSixthRoot_pow_six m
  by_contra hlt
  have h01 : ceilSixthRoot m = 0 ∨ ceilSixthRoot m = 1 := by omega
  rcases h01 with h0 | h1
  · rw [h0] at hspec; norm_num at hspec; omega
  · rw [h1] at hspec; norm_num at hspec; omega

/-- Concrete `Finset` of `z`-rough sifted Goldbach candidates `n ∈ (1, twoN)`
    with `z ≤ n.minFac` and `Nat.Prime (twoN - n)`. -/
def siftedRoughSet (twoN z : Nat) : Finset Nat :=
  (Finset.Ioo 1 twoN).filter (fun n => z ≤ n.minFac ∧ Nat.Prime (twoN - n))

/-- Concrete `Finset` of `z`-rough prime Goldbach representations (`Ω(n) = 1`, i.e. `Nat.Prime n`). -/
def roughPrimeGoldbachSet (twoN z : Nat) : Finset Nat :=
  (siftedRoughSet twoN z).filter (fun n => ArithmeticFunction.cardFactors n = 1)

/-- Concrete `Finset` of `z`-rough `(Ω = 2, 3)` Goldbach representations. -/
def omega23RoughSet (twoN z : Nat) : Finset Nat :=
  (siftedRoughSet twoN z).filter
    (fun n => ArithmeticFunction.cardFactors n = 2 ∨ ArithmeticFunction.cardFactors n = 3)

/-- Concrete `Finset` of `z`-rough `(Ω = 4, 5)` Goldbach representations. -/
def omega45RoughSet (twoN z : Nat) : Finset Nat :=
  (siftedRoughSet twoN z).filter
    (fun n => ArithmeticFunction.cardFactors n = 4 ∨ ArithmeticFunction.cardFactors n = 5)

/-- Concrete `Finset` of all prime Goldbach representations `p1 ∈ (1, twoN)` with
    `Nat.Prime p1 ∧ Nat.Prime (twoN - p1)`. -/
def fullGoldbachPrimeSet (twoN : Nat) : Finset Nat :=
  (Finset.Ioo 1 twoN).filter (fun n => Nat.Prime n ∧ Nat.Prime (twoN - n))

theorem roughPrimeGoldbachSet_subset_fullGoldbachPrimeSet (twoN z : Nat) :
    roughPrimeGoldbachSet twoN z ⊆ fullGoldbachPrimeSet twoN := by
  intro n hn
  simp only [roughPrimeGoldbachSet, siftedRoughSet, fullGoldbachPrimeSet, Finset.mem_filter] at hn ⊢
  refine ⟨hn.1.1, ?_, hn.1.2.2⟩
  exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hn.2

theorem roughPrimeGoldbachSet_card_le_full (twoN z : Nat) :
    (roughPrimeGoldbachSet twoN z).card ≤ (fullGoldbachPrimeSet twoN).card :=
  Finset.card_le_card (roughPrimeGoldbachSet_subset_fullGoldbachPrimeSet twoN z)

/-- Exact 3-way disjoint `Finset` cardinality partition for `2 ≤ z` and `twoN ≤ z ^ 6`:
    `#siftedRoughSet = #roughPrimeGoldbachSet + #omega23RoughSet + #omega45RoughSet`. -/
theorem siftedRoughSet_card_partition {twoN z : Nat} (hz2 : 2 ≤ z) (h6 : twoN ≤ z ^ 6) :
    (siftedRoughSet twoN z).card =
      (roughPrimeGoldbachSet twoN z).card +
        (omega23RoughSet twoN z).card +
        (omega45RoughSet twoN z).card := by
  have hdisj12 : Disjoint (roughPrimeGoldbachSet twoN z) (omega23RoughSet twoN z) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [roughPrimeGoldbachSet, omega23RoughSet, Finset.mem_filter] at hn1 hn2
    omega
  have hdisj123 :
      Disjoint (roughPrimeGoldbachSet twoN z ∪ omega23RoughSet twoN z) (omega45RoughSet twoN z) := by
    rw [Finset.disjoint_left]
    intro n hn12 hn45
    rw [Finset.mem_union] at hn12
    simp only [roughPrimeGoldbachSet, omega23RoughSet, omega45RoughSet, Finset.mem_filter] at hn12 hn45
    rcases hn12 with hn1 | hn2 <;> omega
  have hunion :
      (roughPrimeGoldbachSet twoN z ∪ omega23RoughSet twoN z) ∪ omega45RoughSet twoN z =
        siftedRoughSet twoN z := by
    ext n
    simp only [Finset.mem_union, roughPrimeGoldbachSet, omega23RoughSet, omega45RoughSet,
      Finset.mem_filter]
    constructor
    · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
    · intro hs
      have hIoo : n ∈ Finset.Ioo 1 twoN := (Finset.mem_filter.mp hs).1
      have hzmin : z ≤ n.minFac := (Finset.mem_filter.mp hs).2.1
      have hn1 : 1 < n := (Finset.mem_Ioo.mp hIoo).1
      have hnt : n < twoN := (Finset.mem_Ioo.mp hIoo).2
      have hge1 : 1 ≤ ArithmeticFunction.cardFactors n := one_le_cardFactors_of_one_lt hn1
      have hle5 : ArithmeticFunction.cardFactors n ≤ 5 :=
        cardFactors_le_five_of_sixth_pow_ge hn1 hnt hz2 hzmin h6
      have hcases :
          ArithmeticFunction.cardFactors n = 1 ∨
            (ArithmeticFunction.cardFactors n = 2 ∨ ArithmeticFunction.cardFactors n = 3) ∨
            (ArithmeticFunction.cardFactors n = 4 ∨ ArithmeticFunction.cardFactors n = 5) := by
        omega
      rcases hcases with h1 | h23 | h45
      · exact Or.inl (Or.inl ⟨hs, h1⟩)
      · exact Or.inl (Or.inr ⟨hs, h23⟩)
      · exact Or.inr ⟨hs, h45⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]

/-- Real-valued sifted lower bound on `#fullGoldbachPrimeSet` at `z = ceilSixthRoot twoN` (`twoN ≥ 2`). -/
theorem fullGoldbachPrimeSet_real_lb_at_ceilSixthRoot {twoN : Nat} (h2 : 2 ≤ twoN) :
    ((fullGoldbachPrimeSet twoN).card : Real) ≥
      ((siftedRoughSet twoN (ceilSixthRoot twoN)).card : Real) -
        ((omega23RoughSet twoN (ceilSixthRoot twoN)).card : Real) -
        ((omega45RoughSet twoN (ceilSixthRoot twoN)).card : Real) := by
  let z := ceilSixthRoot twoN
  have hz2 : 2 ≤ z := two_le_ceilSixthRoot h2
  have h6 : twoN ≤ z ^ 6 := le_ceilSixthRoot_pow_six twoN
  have hpart : (siftedRoughSet twoN z).card =
      (roughPrimeGoldbachSet twoN z).card + (omega23RoughSet twoN z).card +
        (omega45RoughSet twoN z).card :=
    siftedRoughSet_card_partition hz2 h6
  have hle : (roughPrimeGoldbachSet twoN z).card ≤ (fullGoldbachPrimeSet twoN).card :=
    roughPrimeGoldbachSet_card_le_full twoN z
  have hpartR : ((siftedRoughSet twoN z).card : Real) =
      ((roughPrimeGoldbachSet twoN z).card : Real) + ((omega23RoughSet twoN z).card : Real) +
        ((omega45RoughSet twoN z).card : Real) := by
    exact_mod_cast hpart
  have hleR : ((roughPrimeGoldbachSet twoN z).card : Real) ≤ ((fullGoldbachPrimeSet twoN).card : Real) := by
    exact_mod_cast hle
  linarith

/-- Nonemptiness of `fullGoldbachPrimeSet twoN` directly produces a literal prime pair `(p1, p2)`
    with `Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = twoN`. -/
theorem exists_goldbach_prime_pair_of_card_pos {twoN : Nat}
    (hpos : (0 : Real) < ((fullGoldbachPrimeSet twoN).card : Real)) :
    ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = twoN := by
  have hnat : 0 < (fullGoldbachPrimeSet twoN).card := by
    exact_mod_cast hpos
  obtain ⟨p1, hp1⟩ := Finset.card_pos.mp hnat
  simp only [fullGoldbachPrimeSet, Finset.mem_filter, Finset.mem_Ioo] at hp1
  refine ⟨p1, twoN - p1, hp1.2.1, hp1.2.2, ?_⟩
  omega

/-! ### Part 2: Structural Positivity of `c2RatUpper + c3RatUpper M3` -/

lemma foldl_nonneg_of_mem_nonneg (L : List Rat) (f : Rat → Rat → Rat)
    (hf : ∀ acc x, 0 ≤ acc → 0 ≤ x → 0 ≤ f acc x)
    (hL : ∀ x ∈ L, 0 ≤ x) :
    ∀ acc : Rat, 0 ≤ acc → 0 ≤ L.foldl f acc := by
  induction L with
  | nil => intro acc hacc; exact hacc
  | cons a tl ih =>
    intro acc hacc
    exact ih (fun x hx => hL x (List.mem_cons_of_mem a hx)) (f acc a)
      (hf acc a hacc (hL a (List.mem_cons_self a tl)))

theorem log2RatLo_pos : (0 : Rat) < log2RatLo := by
  unfold log2RatLo
  have htail : ∀ (L : List Nat) (acc : Rat), 0 < acc →
      0 < L.foldl (fun a k => a + (2 : Rat) / (((2 * k + 1 : Nat) : Rat) * ((3 ^ (2 * k + 1) : Nat) : Rat))) acc := by
    intro L
    induction L with
    | nil => intro acc hacc; exact hacc
    | cons k tl ih =>
      intro acc hacc
      apply ih
      have hterm : (0 : Rat) ≤ (2 : Rat) / (((2 * k + 1 : Nat) : Rat) * ((3 ^ (2 * k + 1) : Nat) : Rat)) := by
        positivity
      linarith
  have h10 : List.range 10 = 0 :: (List.range 9).map Nat.succ := List.range_succ_eq_map 9
  rw [h10, List.foldl_cons]
  apply htail
  norm_num

theorem c2RatUpper_pos : (0 : Rat) < c2RatUpper := by
  unfold c2RatUpper log2RatHi
  have hlo : (0 : Rat) < log2RatLo := log2RatLo_pos
  have hl54 : (0 : Rat) ≤
      (List.range 6).foldl
        (fun acc k => acc + (2 : Rat) / (((2 * k + 1 : Nat) : Rat) * ((9 ^ (2 * k + 1) : Nat) : Rat))) 0 := by
    have hstep : ∀ (L : List Nat) (acc : Rat), 0 ≤ acc →
        0 ≤ L.foldl (fun a k => a + (2 : Rat) / (((2 * k + 1 : Nat) : Rat) * ((9 ^ (2 * k + 1) : Nat) : Rat))) acc := by
      intro L
      induction L with
      | nil => intro acc hacc; exact hacc
      | cons k tl ih =>
        intro acc hacc
        apply ih
        have ht : (0 : Rat) ≤ (2 : Rat) / (((2 * k + 1 : Nat) : Rat) * ((9 ^ (2 * k + 1) : Nat) : Rat)) := by
          positivity
        linarith
    exact hstep (List.range 6) 0 (by norm_num)
  have hrem : (0 : Rat) ≤ (162 : Rat) / ((1040 * (9 ^ 13) : Nat) : Rat) := by positivity
  have htail2 : (0 : Rat) ≤ (18 : Rat) / ((168 * (3 ^ 21) : Nat) : Rat) := by positivity
  dsimp only []
  linarith

theorem c3RatUpper_nonneg (M3 : Nat) : (0 : Rat) ≤ c3RatUpper M3 := by
  unfold c3RatUpper
  dsimp only []
  by_cases hM : M3 = 0
  · subst hM; simp
  · have hMpos : (0 : Rat) < (M3 : Rat) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hh3_pos : (0 : Rat) < ((1 : Rat) / 3 - 1 / 6) / (M3 : Rat) := div_pos (by norm_num) hMpos
    apply foldl_nonneg_of_mem_nonneg
    · intro acc1 i hacc1 hi
      dsimp only []
      apply foldl_nonneg_of_mem_nonneg
      · intro acc2 j hacc2 hj
        dsimp only []
        have ha1 : (0 : Rat) < 1 / 6 + i * (((1 : Rat) / 3 - 1 / 6) / (M3 : Rat)) :=
          add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hi (le_of_lt hh3_pos))
        have ha2 : (0 : Rat) < 1 / 6 + j * (((1 : Rat) / 3 - 1 / 6) / (M3 : Rat)) :=
          add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hj (le_of_lt hh3_pos))
        split_ifs with _h1 _h2 h3 _h4
        · exact hacc2
        · exact hacc2
        · exact hacc2
        · refine add_nonneg hacc2 (div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hh3_pos) ?_) (by norm_num))
            (mul_nonneg (mul_nonneg (le_of_lt ha1) (le_of_lt ha2)) (le_trans (le_of_lt ha2) (le_max_left _ _))))
          linarith [not_le.mp h3]
        · refine add_nonneg hacc2 (div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hh3_pos) ?_) (by norm_num))
            (mul_nonneg (mul_nonneg (le_of_lt ha1) (le_of_lt ha2)) (le_trans (le_of_lt ha2) (le_max_left _ _))))
          linarith [not_le.mp h3]
      · intro x hx
        simp at hx
        rcases hx with ⟨a, _, rfl⟩
        exact Nat.cast_nonneg a
      · exact hacc1
    · intro x hx
      simp at hx
      rcases hx with ⟨a, _, rfl⟩
      exact Nat.cast_nonneg a
    · norm_num

theorem c23RatUpper_real_pos (M3 : Nat) :
    (0 : Real) < ((c2RatUpper + c3RatUpper M3 : Rat) : Real) := by
  have hpos : (0 : Rat) < c2RatUpper + c3RatUpper M3 :=
    add_pos_of_pos_of_nonneg c2RatUpper_pos (c3RatUpper_nonneg M3)
  exact_mod_cast hpos

/-! ### Part 3: Minor-Arc Fejer-Tube Cauchy-Schwarz Floor & Farey Bounded-Overlap AM-GM Bound -/

/-- Elementary discrete Cauchy-Schwarz inequality `(∑_{i ∈ T} f_i)^2 ≤ |T| * ∑_{i ∈ T} f_i^2`. -/
theorem finset_sum_sq_le_card_mul_sum_sq {ι : Type*} (T : Finset ι) (f : ι → Real) :
    (∑ i ∈ T, f i) ^ 2 ≤ (T.card : Real) * ∑ i ∈ T, (f i) ^ 2 := by
  have hnonneg : (0 : Real) ≤ ∑ i ∈ T, ∑ j ∈ T, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hexp :
      (∑ i ∈ T, ∑ j ∈ T, (f i - f j) ^ 2) =
        2 * (T.card : Real) * (∑ i ∈ T, (f i) ^ 2) - 2 * (∑ i ∈ T, f i) ^ 2 := by
    have hinner : ∀ i : ι,
        (∑ j ∈ T, (f i - f j) ^ 2) =
          (T.card : Real) * (f i) ^ 2 - f i * (2 * ∑ j ∈ T, f j) + ∑ j ∈ T, (f j) ^ 2 := by
      intro i
      have h1 : ∀ j : ι, (f i - f j) ^ 2 = (f i) ^ 2 - f i * (2 * f j) + (f j) ^ 2 := by
        intro j; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- Minor-Arc Fejer-Tube Triangle-Inequality Floor:
    If every minor-arc frequency `a ∈ S` is covered with constant total weight `∑_{i ∈ T} W(i, a) = c`,
    then taking absolute values inside each tube `i ∈ T` forces the quadratic floor
    `c^2 * (∑_{a ∈ S} e_a)^2 ≤ |T| * ∑_{i ∈ T} (∑_{a ∈ S} W(i, a) * e_a)^2`. -/
theorem fejer_tube_triangle_floor_bound {ι α : Type*}
    (T : Finset ι) (S : Finset α) (W : ι → α → Real) (e : α → Real) (c : Real)
    (hcov : ∀ a ∈ S, ∑ i ∈ T, W i a = c) :
    c ^ 2 * (∑ a ∈ S, e a) ^ 2 ≤
      (T.card : Real) * ∑ i ∈ T, (∑ a ∈ S, W i a * e a) ^ 2 := by
  have hcs := finset_sum_sq_le_card_mul_sum_sq T (fun i => ∑ a ∈ S, W i a * e a)
  have hfub : (∑ i ∈ T, ∑ a ∈ S, W i a * e a) = c * ∑ a ∈ S, e a := by
    rw [Finset.sum_comm]
    have hcongr : ∀ a ∈ S, (∑ i ∈ T, W i a * e a) = c * e a := by
      intro a ha
      rw [← Finset.sum_mul, hcov a ha]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  rw [hfub] at hcs
  nlinarith [hcs]

/-- Symmetric Farey bounded-overlap AM-GM inequality:
    If `rel` is symmetric on `S` and every `i ∈ S` overlaps at most `M` neighbors `j ∈ S`,
    then `∑_{i ∈ S} ∑_{j ∈ S, rel i j} E_i * E_j ≤ M * ∑_{i ∈ S} E_i^2`. -/
theorem farey_bounded_overlap_amgm_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (rel : ι → ι → Prop) [DecidableRel rel]
    (hsym : ∀ i j, rel i j → rel j i)
    (E : ι → Real) (M : Real)
    (hdeg : ∀ i ∈ S, ((S.filter (rel i)).card : Real) ≤ M) :
    (∑ i ∈ S, ∑ j ∈ S.filter (rel i), E i * E j) ≤ M * ∑ i ∈ S, (E i) ^ 2 := by
  have hamgm :
      2 * (∑ i ∈ S, ∑ j ∈ S.filter (rel i), E i * E j) ≤
        (∑ i ∈ S, ∑ j ∈ S.filter (rel i), (E i) ^ 2) +
          (∑ i ∈ S, ∑ j ∈ S.filter (rel i), (E j) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    nlinarith [sq_nonneg (E i - E j)]
  have hswap :
      (∑ i ∈ S, ∑ j ∈ S.filter (rel i), (E j) ^ 2) =
        ∑ j ∈ S, ∑ i ∈ S.filter (rel j), (E j) ^ 2 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : rel i j
    · rw [if_pos h, if_pos (hsym i j h)]
    · have h' : ¬ rel j i := fun hji => h (hsym j i hji)
      rw [if_neg h, if_neg h']
  have hconst :
      (∑ i ∈ S, ∑ j ∈ S.filter (rel i), (E i) ^ 2) ≤ M * ∑ i ∈ S, (E i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hdeg i hi) (sq_nonneg (E i))
  rw [hswap] at hamgm
  linarith

/-! ### Part 4: Pell-Bracket Rational Certificate & Uniform 3-Interval Real `Min-ZD` Theorem -/

/-- Exact rational certificate `32593 / 169344 = (97 + 1/336) / 504` strictly above
    `θ_* = (√28225 - 71) / 504` and strictly below Perelli-Pintz's `7 / 36 = 98 / 504`. -/
def minZdThetaCert : Rat := 32593 / 169344

theorem pell_28225_bracket_and_min_zd_quadratic_cert :
    168 ^ 2 = 28224 ∧
    56449 ^ 2 - 336 ^ 2 * 28225 = 1 ∧
    (97 / 504 : Rat) < minZdThetaCert ∧
    minZdThetaCert < (7 / 36 : Rat) ∧
    252 * (97 / 504 : Rat) ^ 2 + 71 * (97 / 504 : Rat) - 23 < 0 ∧
    (0 : Rat) < 252 * minZdThetaCert ^ 2 + 71 * minZdThetaCert - 23 := by
  unfold minZdThetaCert
  norm_num

/-- Classical Ingham-Huxley-Jutila two-parameter zero-density exponent `A_{IHJ}(σ)` on `[1/2, 1)`. -/
noncomputable def aIHJ (σ : Real) : Real :=
  if σ ≤ 3 / 4 then 3 / (2 - σ)
  else if σ ≤ 11 / 14 then 3 / (3 * σ - 1)
  else 2

/-- Uniform 3-interval real `Min-ZD` peak-shaving theorem:
    For every `θ ∈ [32593 / 169344, 1 / 4]` (in particular at `θ = 32593 / 169344 < 7 / 36`)
    and `α_Q = (1 - 4*θ) / 8`, across `100%` of `σ ∈ [1/2, 1)` without grid sampling:
    `min(aIHJ(σ) * (1 + α_Q - θ) * (1 - σ), α_Q + (7/3) * (1 - θ) * (1 - σ)) < 2 * (1 - σ)`. -/
theorem min_zd_uniform_strict_sub_two_one_sub_sigma
    {θ : Real} (hθ_lo : (32593 / 169344 : Real) ≤ θ) (_hθ_hi : θ ≤ 1 / 4)
    {σ : Real} (_hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ < 1) :
    let αQ : Real := (1 - 4 * θ) / 8
    min (aIHJ σ * (1 + αQ - θ) * (1 - σ)) (αQ + (7 / 3 : Real) * (1 - θ) * (1 - σ)) <
      2 * (1 - σ) := by
  intro αQ
  have h1s_pos : 0 < 1 - σ := by linarith
  by_cases h1 : σ ≤ 3 / 4
  · -- Interval 1: σ ∈ [1/2, 3/4], summed-CGL alone is strictly < 2*(1 - σ) since θ > 5/26
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    dsimp [αQ]
    nlinarith
  · push_neg at h1
    by_cases h2 : σ ≤ 11 / 14
    · -- Interval 2: σ ∈ (3/4, 11/14], split at exact rational separator 1 - σ = 6599674375 / 26556300288
      by_cases hmid : 1 - σ ≤ (6599674375 / 26556300288 : Real)
      · -- Upper half of (3/4, 11/14]: Huxley branch 3 / (3*σ - 1) * ((9 - 12*θ)/8) < 2
        refine lt_of_le_of_lt (min_le_left _ _) ?_
        have ha : aIHJ σ = 3 / (3 * σ - 1) := by
          unfold aIHJ
          rw [if_neg (not_le.mpr h1), if_pos h2]
        rw [ha]
        have h3s_pos : 0 < 3 * σ - 1 := by linarith
        have hratio : 3 / (3 * σ - 1) * (1 + αQ - θ) < 2 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ h3s_pos]
          dsimp [αQ]
          linarith
        nlinarith
      · -- Lower half of (3/4, 11/14]: summed-CGL branch αQ + (7/3)*(1 - θ)*(1 - σ) < 2*(1 - σ)
        push_neg at hmid
        refine lt_of_le_of_lt (min_le_right _ _) ?_
        dsimp [αQ]
        nlinarith
    · -- Interval 3: σ ∈ (11/14, 1), Jutila branch A = 2 gives 2 * ((9 - 12*θ)/8) * (1 - σ) < 2*(1 - σ)
      push_neg at h2
      refine lt_of_le_of_lt (min_le_left _ _) ?_
      have ha : aIHJ σ = 2 := by
        unfold aIHJ
        rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2)]
      rw [ha]
      dsimp [αQ]
      nlinarith

end GoldbachZfcReduction
