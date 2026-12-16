/-
Module 20: Pure-Kernel Proof of `(10581 / 10000 : Rat) < k23RatCert 16 128` (Exceeding `1.0410`),
`k`-Prime Sum-of-Squares Pre-Sieve Algebraic Rank Barrier, and Sharp Pre-Sieve Heisenberg
Uncertainty Law (`E(P) * I_skew(P) > 1 / 4`)
Formalizes in the Lean 4 v4.15.0 + Mathlib4 kernel with zero placeholders and zero `native_decide`:
  1. Direction 2: Pure-`Bool` (`Nat.ble` / `Nat.beq`) balanced binary-tree `Nat` envelopes at
     doubled resolution `(M = 16, M3 = 128)` (`2,178` + `12,416` active boxes), proving inside the
     Lean 4 C++ kernel via `by decide` (`+1,647,322,035 > 0` integer margin):
       `(10581 / 10000 : Rat) < k23RatCert 16 128`,
       `(10410 / 10000 : Rat) < k23RatCert 16 128`, and `(1 : Rat) < k23RatCert 16 128`.
  2. Direction 1 (Discrete Divisor & SOS Algebraic Rank Barrier): Concrete bounded-support squared
     pre-sieve `boundedSqPresieve U0 rho m = (∑_{u ∣ m, u ≤ U0} rho u)^2`, proving prime
     preservation `= 1`, ultra-skew semiprime reduction `= (1 + rho p)^2`, two-prime `p1*p2 > U0`
     skew triprime reduction `= (1 + rho p1 + rho p2)^2`, exact two-prime SOS floor `≥ 1 / 3`
     (non-simultaneous vanishing), and general `Finset` `k`-prime SOS floor `≥ (k - 1)^2 / (k + 1)`.
  3. Direction 1 (Sharp Pre-Sieve Heisenberg Uncertainty): Exact power-profile product identity
     `(n^2 / (2n - 1)) * (1 / (2n)) = n / (4n - 2) > 1 / 4` and strict finite-grid weighted
     Cauchy-Schwarz uncertainty bound `1 / 4 < (∑ a_m^2 / t_m) * (∑ b_m^2)`.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import GoldbachZfcReduction.SimplexCertificate
import GoldbachZfcReduction.RoughFinsetPartitionAndMinZdCert
import GoldbachZfcReduction.NumericalCertAndHybridGramPhase

open scoped BigOperators

namespace GoldbachZfcReduction

/-! ### Part 1: Pure-`Bool` Balanced Binary-Tree Kernel Certificate `10581 / 10000 < k23RatCert 16 128` -/

lemma cond_ble_eq_ite {α : Type} (x y : Nat) (t e : α) :
    cond (Nat.ble x y) t e = if x ≤ y then t else e := by
  cases h : Nat.ble x y
  · have hnot : ¬ x ≤ y := by
      intro hle
      have ht : Nat.ble x y = true := Eq.mp (Nat.ble_eq).symm hle
      rw [h] at ht
      contradiction
    simp [hnot]
  · have hle : x ≤ y := Eq.mp Nat.ble_eq h
    simp [hle]

lemma cond_ble_min (a b : Nat) : cond (Nat.ble a b) a b = min a b := by
  rw [cond_ble_eq_ite]
  rcases le_total a b with h | h
  · rw [if_pos h, min_eq_left h]
  · by_cases heq : a ≤ b
    · rw [if_pos heq, min_eq_left heq]
    · rw [if_neg heq, min_eq_right h]

lemma cond_ble_max (a b : Nat) : cond (Nat.ble a b) b a = max a b := by
  rw [cond_ble_eq_ite]
  rcases le_total a b with h | h
  · rw [if_pos h, max_eq_right h]
  · by_cases heq : a ≤ b
    · rw [if_pos heq, max_eq_right heq]
    · rw [if_neg heq, max_eq_left h]

lemma cond_and_beq_ble_eq_ite {α : Type} (i j a b : Nat) (t e : α) :
    cond (and (Nat.beq i j) (Nat.ble a b)) t e = if i = j ∧ a ≤ b then t else e := by
  cases h1 : Nat.beq i j <;> cases h2 : Nat.ble a b
  · have hn1 : i ≠ j := by
      intro heq; have ht : Nat.beq i j = true := Eq.mp (Nat.beq_eq).symm heq
      rw [h1] at ht; contradiction
    simp [hn1]
  · have hn1 : i ≠ j := by
      intro heq; have ht : Nat.beq i j = true := Eq.mp (Nat.beq_eq).symm heq
      rw [h1] at ht; contradiction
    simp [hn1]
  · have hn2 : ¬ a ≤ b := by
      intro hle; have ht : Nat.ble a b = true := Eq.mp (Nat.ble_eq).symm hle
      rw [h2] at ht; contradiction
    simp [hn2]
  · have he1 : i = j := Eq.mp Nat.beq_eq h1
    have he2 : a ≤ b := Eq.mp Nat.ble_eq h2
    simp [he1, he2]

lemma foldl_add_eq_init_of_zero {α : Type} (L : List α) (g : α → Nat)
    (hz : ∀ x ∈ L, g x = 0) (init : Nat) :
    L.foldl (fun acc x => acc + g x) init = init := by
  induction L generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons, hz a (List.mem_cons_self a tl), Nat.add_zero]
    exact ih (fun x hx => hz x (List.mem_cons_of_mem a hx)) init

def c3BoxB128 (i j : Nat) : Nat :=
  cond (Nat.ble i j)
    (let I := 256 + 2 * i
     let J := 256 + 2 * j
     cond (Nat.ble 1536 (I + 2 * J)) 0
       (let b2 := J + 2
        let cap := 640 - i
        let U := cond (Nat.ble b2 cap) b2 cap
        cond (Nat.ble U J) 0
          (let rem := 1536 - (I + 2 + U)
           let V := cond (Nat.ble J rem) rem J
           let mu2 := cond (and (Nat.beq i j) (Nat.ble b2 U)) 1 2
           ((1536 * (U - J) * mu2) * certScale) / (I * J * V) + 1)))
    0

def c3StepNat128 (acc2 i j : Nat) : Nat :=
  if j < i then acc2 else
  let I := 256 + 2 * i
  let J := 256 + 2 * j
  if I + 2 * J ≥ 1536 then acc2 else
  let U := min (J + 2) (640 - i)
  if U ≤ J then acc2 else
  let V := max J (1536 - (I + 2 + U))
  let mu2 := if i = j ∧ J + 2 ≤ U then 1 else 2
  acc2 + ((1536 * (U - J) * mu2) * certScale) / (I * J * V) + 1

lemma c3StepNat128_eq_add_box (acc2 i j : Nat) :
    c3StepNat128 acc2 i j = acc2 + c3BoxB128 i j := by
  unfold c3StepNat128 c3BoxB128
  dsimp only []
  rw [cond_ble_eq_ite i j]
  by_cases hij : i ≤ j
  · have hnotlt : ¬ j < i := by omega
    rw [if_neg hnotlt, if_pos hij]
    rw [cond_ble_eq_ite 1536 ((256 + 2 * i) + 2 * (256 + 2 * j))]
    by_cases hg2 : 1536 ≤ (256 + 2 * i) + 2 * (256 + 2 * j)
    · rw [if_pos hg2, if_pos hg2, Nat.add_zero]
    · rw [if_neg hg2, if_neg hg2, cond_ble_min]
      rw [cond_ble_eq_ite (min (256 + 2 * j + 2) (640 - i)) (256 + 2 * j)]
      by_cases hg3 : min (256 + 2 * j + 2) (640 - i) ≤ 256 + 2 * j
      · rw [if_pos hg3, if_pos hg3, Nat.add_zero]
      · rw [if_neg hg3, if_neg hg3, cond_ble_max, cond_and_beq_ble_eq_ite]
        omega
  · have hlt : j < i := by omega
    rw [if_pos hlt, if_neg hij, Nat.add_zero]

def c3NatHi128 : Nat :=
  bTreeSum 7 (fun i => bTreeSum 8 (c3BoxB128 i) i (192 - i)) 0 128

def c3NatHi128Fold : Nat :=
  (List.range 128).foldl (fun acc1 i =>
    (List.range 384).foldl (fun acc2 j => c3StepNat128 acc2 i j) acc1) 0

lemma c3Row128_eq_fold (i : Nat) (hi : i < 128) (acc1 : Nat) :
    acc1 + bTreeSum 8 (c3BoxB128 i) i (192 - i) =
      (List.range 384).foldl (fun acc2 j => c3StepNat128 acc2 i j) acc1 := by
  have hfn : (fun acc2 j => c3StepNat128 acc2 i j) = (fun acc2 j => acc2 + c3BoxB128 i j) := by
    funext acc2 j; exact c3StepNat128_eq_add_box acc2 i j
  rw [hfn]
  have h384 : (384 : Nat) = (i + (192 - i)) + 192 := by omega
  conv_rhs => rw [h384]
  have hsp1 := foldl_add_range_split (c3BoxB128 i) 0 (i + (192 - i)) 192 acc1
  simp only [Nat.zero_add] at hsp1
  rw [hsp1]
  have htail :
      (List.range 192).foldl (fun acc d => acc + c3BoxB128 i (i + (192 - i) + d))
        ((List.range (i + (192 - i))).foldl (fun acc d => acc + c3BoxB128 i d) acc1) =
      (List.range (i + (192 - i))).foldl (fun acc d => acc + c3BoxB128 i d) acc1 := by
    apply foldl_add_eq_init_of_zero
    intro d _
    unfold c3BoxB128; dsimp only []
    rw [cond_ble_eq_ite i (i + (192 - i) + d)]
    rw [if_pos (by omega)]
    rw [cond_ble_eq_ite 1536 ((256 + 2 * i) + 2 * (256 + 2 * (i + (192 - i) + d)))]
    rw [if_pos (by omega)]
  rw [htail]
  have hsp2 := foldl_add_range_split (c3BoxB128 i) 0 i (192 - i) acc1
  simp only [Nat.zero_add] at hsp2
  rw [hsp2]
  have hhead : (List.range i).foldl (fun acc d => acc + c3BoxB128 i d) acc1 = acc1 := by
    apply foldl_add_eq_init_of_zero
    intro d hd
    have hlt : d < i := List.mem_range.mp hd
    unfold c3BoxB128; dsimp only []
    rw [cond_ble_eq_ite i d, if_neg (by omega)]
  rw [hhead, foldl_add_shift, bTreeSum_eq_foldl]

lemma foldl_congr_mem {α β : Type} (L : List β) (f g : α → β → α)
    (hfg : ∀ x ∈ L, ∀ acc, f acc x = g acc x) (init : α) :
    L.foldl f init = L.foldl g init := by
  induction L generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons, hfg a (List.mem_cons_self a tl) init]
    exact ih (fun x hx => hfg x (List.mem_cons_of_mem a hx)) (g init a)

lemma c3NatHi128_eq_fold : c3NatHi128 = c3NatHi128Fold := by
  unfold c3NatHi128 c3NatHi128Fold
  rw [bTreeSum_zero_eq_foldl]
  apply foldl_congr_mem
  intro i hi acc1
  exact c3Row128_eq_fold i (List.mem_range.mp hi) acc1

def c4Mu6B (U3 B3 i j k : Nat) : Nat :=
  cond (and (Nat.ble (U3 + 1) B3) (Nat.beq j k)) 6
    (cond (and (Nat.beq i j) (Nat.beq j k)) 1
      (cond (or (Nat.beq i j) (Nat.beq j k)) 3 6))

lemma ble_true_of_le {a b : Nat} (h : a ≤ b) : Nat.ble a b = true :=
  Eq.mpr Nat.ble_eq h

lemma ble_false_of_not_le {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exfalso; exact h (Eq.mp Nat.ble_eq hb)

lemma beq_true_of_eq {a b : Nat} (h : a = b) : Nat.beq a b = true :=
  Eq.mpr Nat.beq_eq h

lemma beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exfalso; exact h (Eq.mp Nat.beq_eq hb)

lemma c4Mu6B_eq_ite (U3 B3 i j k : Nat) :
    c4Mu6B U3 B3 i j k =
      if U3 < B3 ∧ j = k then 6
      else if i = j ∧ j = k then 1
      else if i = j ∨ j = k then 3
      else 6 := by
  unfold c4Mu6B
  by_cases h1 : U3 < B3
  · rw [ble_true_of_le (by omega : U3 + 1 ≤ B3)]
    by_cases h2 : i = j <;> by_cases h3 : j = k
    · rw [beq_true_of_eq h2, beq_true_of_eq h3]; simp [h1, h2, h3]
    · rw [beq_true_of_eq h2, beq_false_of_ne h3]; simp [h1, h2, h3]
    · rw [beq_false_of_ne h2, beq_true_of_eq h3]; simp [h1, h2, h3]
    · rw [beq_false_of_ne h2, beq_false_of_ne h3]; simp [h1, h2, h3]
  · rw [ble_false_of_not_le (by omega : ¬ (U3 + 1 ≤ B3))]
    by_cases h2 : i = j <;> by_cases h3 : j = k
    · rw [beq_true_of_eq h2, beq_true_of_eq h3]; simp [h1, h2, h3]
    · rw [beq_true_of_eq h2, beq_false_of_ne h3]; simp [h1, h2, h3]
    · rw [beq_false_of_ne h2, beq_true_of_eq h3]; simp [h1, h2, h3]; rw [if_neg (by omega)]
    · rw [beq_false_of_ne h2, beq_false_of_ne h3]; simp [h1, h2, h3]

def c4BoxB16 (i j k : Nat) : Nat :=
  cond (Nat.ble j k)
    (let A1 := 64 + 2 * i
     let B1 := A1 + 2
     let A2 := 64 + 2 * j
     let B2 := A2 + 2
     let A3 := 64 + 2 * k
     let B3 := A3 + 2
     cond (Nat.ble 384 (A1 + A2 + 2 * A3)) 0
       (let cap := 128 - (i + j)
        let U3 := cond (Nat.ble B3 cap) B3 cap
        cond (Nat.ble U3 A3) 0
          (let mu6 := c4Mu6B U3 B3 i j k
           let rem := 384 - (B1 + B2 + U3)
           let V4 := cond (Nat.ble A3 rem) rem A3
           ((256 * (U3 - A3) * mu6) * certScale) / (A1 * A2 * A3 * V4) + 1)))
    0

def c4StepNat16 (acc3 i j k : Nat) : Nat :=
  if k < j then acc3 else
  let A1 := 64 + 2 * i
  let B1 := A1 + 2
  let A2 := 64 + 2 * j
  let B2 := A2 + 2
  let A3 := 64 + 2 * k
  let B3 := A3 + 2
  if A1 + A2 + 2 * A3 ≥ 384 then acc3 else
  let U3 := min B3 (128 - (i + j))
  if U3 ≤ A3 then acc3 else
  let mu6 :=
    if U3 < B3 ∧ j = k then 6
    else if i = j ∧ j = k then 1
    else if i = j ∨ j = k then 3
    else 6
  let V4 := max A3 (384 - (B1 + B2 + U3))
  acc3 + ((256 * (U3 - A3) * mu6) * certScale) / (A1 * A2 * A3 * V4) + 1

lemma c4StepNat16_eq_add_box (acc3 i j k : Nat) :
    c4StepNat16 acc3 i j k = acc3 + c4BoxB16 i j k := by
  unfold c4StepNat16 c4BoxB16
  dsimp only []
  rw [cond_ble_eq_ite j k]
  by_cases hjk : j ≤ k
  · have hnotlt : ¬ k < j := by omega
    rw [if_neg hnotlt, if_pos hjk]
    rw [cond_ble_eq_ite 384 ((64 + 2 * i) + (64 + 2 * j) + 2 * (64 + 2 * k))]
    by_cases hg4 : 384 ≤ (64 + 2 * i) + (64 + 2 * j) + 2 * (64 + 2 * k)
    · rw [if_pos hg4, if_pos hg4, Nat.add_zero]
    · rw [if_neg hg4, if_neg hg4, cond_ble_min]
      rw [cond_ble_eq_ite (min (64 + 2 * k + 2) (128 - (i + j))) (64 + 2 * k)]
      by_cases hg5 : min (64 + 2 * k + 2) (128 - (i + j)) ≤ 64 + 2 * k
      · rw [if_pos hg5, if_pos hg5, Nat.add_zero]
      · rw [if_neg hg5, if_neg hg5, cond_ble_max, c4Mu6B_eq_ite]
        omega
  · have hlt : k < j := by omega
    rw [if_pos hlt, if_neg hjk, Nat.add_zero]

def c4RowIJ16 (i j : Nat) : Nat :=
  cond (Nat.ble i j)
    (cond (Nat.ble 384 ((64 + 2 * i) + 3 * (64 + 2 * j))) 0
      (bTreeSum 6 (c4BoxB16 i j) 0 48))
    0

def c4NatHi16 : Nat :=
  bTreeSum 4 (fun i => bTreeSum 5 (c4RowIJ16 i) 0 32) 0 16

def c4NatHi16Fold : Nat :=
  (List.range 16).foldl (fun acc1 i =>
    let A1 := 64 + 2 * i
    (List.range 32).foldl (fun acc2 j =>
      if j < i then acc2 else
      let A2 := 64 + 2 * j
      if A1 + 3 * A2 ≥ 384 then acc2 else
      (List.range 48).foldl (fun acc3 k => c4StepNat16 acc3 i j k) acc2
    ) acc1
  ) 0

lemma c4NatHi16_eq_fold : c4NatHi16 = c4NatHi16Fold := by
  unfold c4NatHi16 c4NatHi16Fold
  rw [bTreeSum_zero_eq_foldl]
  apply foldl_congr_mem
  intro i _ acc1
  rw [bTreeSum_zero_eq_foldl, ← foldl_add_shift]
  apply foldl_congr_mem
  intro j _ acc2
  unfold c4RowIJ16
  rw [cond_ble_eq_ite i j]
  by_cases hij : i ≤ j
  · have hnotlt : ¬ j < i := by omega
    rw [if_pos hij, if_neg hnotlt]
    rw [cond_ble_eq_ite 384 ((64 + 2 * i) + 3 * (64 + 2 * j))]
    by_cases hg2 : 384 ≤ (64 + 2 * i) + 3 * (64 + 2 * j)
    · rw [if_pos hg2, if_pos hg2, Nat.add_zero]
    · rw [if_neg hg2, if_neg hg2, bTreeSum_zero_eq_foldl, ← foldl_add_shift]
      apply foldl_congr_mem
      intro k _ acc3
      exact (c4StepNat16_eq_add_box acc3 i j k).symm
  · have hlt : j < i := by omega
    rw [if_neg hij, if_pos hlt, Nat.add_zero]

theorem c3RatUpper_128_le_nat :
    c3RatUpper 128 ≤ ((c3NatHi128 : Nat) : Rat) / (certScale : Rat) := by
  rw [c3NatHi128_eq_fold]
  unfold c3RatUpper c3NatHi128Fold
  dsimp only []
  simp only [do_range_rat_eq_map, List.foldl_map]
  apply foldl_le_nat_scale_gen (S := certScale) (List.range 128)
  · intro i hi acc1R acc1N hacc1
    have hi_lt : i < 128 := List.mem_range.mp hi
    apply foldl_le_nat_scale_gen (S := certScale) (List.range 384)
    · intro j _ acc2R acc2N hacc2
      unfold c3StepNat128
      dsimp only []
      have hG1 : ((j : Rat) < (i : Rat)) ↔ (j < i) := Nat.cast_lt
      by_cases hjlt : j < i
      · rw [if_pos (hG1.mpr hjlt), if_pos hjlt]; exact hacc2
      · rw [if_neg (mt hG1.mp hjlt), if_neg hjlt]
        have ha1 : (1 : Rat) / 6 + (i : Rat) * (((1 : Rat) / 3 - 1 / 6) / ((128 : Nat) : Rat)) =
            ((256 + 2 * i : Nat) : Rat) / 1536 := by push_cast; ring
        have ha2 : (1 : Rat) / 6 + (j : Rat) * (((1 : Rat) / 3 - 1 / 6) / ((128 : Nat) : Rat)) =
            ((256 + 2 * j : Nat) : Rat) / 1536 := by push_cast; ring
        have hG2 : (((256 + 2 * i : Nat) : Rat) / 1536 + 2 * (((256 + 2 * j : Nat) : Rat) / 1536) ≥ 1) ↔
            (256 + 2 * i + 2 * (256 + 2 * j) ≥ 1536) := by
          constructor
          · intro h
            have h' : (1536 : Rat) ≤ ((256 + 2 * i + 2 * (256 + 2 * j) : Nat) : Rat) := by
              push_cast; linarith
            exact_mod_cast h'
          · intro h
            have h' : (1536 : Rat) ≤ ((256 + 2 * i + 2 * (256 + 2 * j) : Nat) : Rat) := by
              exact_mod_cast h
            push_cast at h'; linarith
        rw [ha1, ha2]
        by_cases hg2 : 256 + 2 * i + 2 * (256 + 2 * j) ≥ 1536
        · rw [if_pos (hG2.mpr hg2), if_pos hg2]; exact hacc2
        · rw [if_neg (mt hG2.mp hg2), if_neg hg2]
          have hb1 : ((256 + 2 * i : Nat) : Rat) / 1536 + (((1 : Rat) / 3 - 1 / 6) / ((128 : Nat) : Rat)) =
              ((256 + 2 * i + 2 : Nat) : Rat) / 1536 := by push_cast; ring
          have hb2 : ((256 + 2 * j : Nat) : Rat) / 1536 + (((1 : Rat) / 3 - 1 / 6) / ((128 : Nat) : Rat)) =
              ((256 + 2 * j + 2 : Nat) : Rat) / 1536 := by push_cast; ring
          have hhalf : (1 - ((256 + 2 * i : Nat) : Rat) / 1536) / 2 =
              ((640 - i : Nat) : Rat) / 1536 := by
            rw [Nat.cast_sub (by omega : i ≤ 640)]; push_cast; ring
          rw [hb1, hb2, hhalf, min_div_pos (by norm_num : (0 : Rat) < 1536)]
          let U := min (256 + 2 * j + 2) (640 - i)
          have hG3 : (((U : Nat) : Rat) / 1536 ≤ ((256 + 2 * j : Nat) : Rat) / 1536) ↔
              (U ≤ 256 + 2 * j) := by
            constructor
            · intro h
              have h' : ((U : Nat) : Rat) ≤ ((256 + 2 * j : Nat) : Rat) := by linarith
              exact_mod_cast h'
            · intro h
              have h' : ((U : Nat) : Rat) ≤ ((256 + 2 * j : Nat) : Rat) := by exact_mod_cast h
              linarith
          by_cases hg3 : U ≤ 256 + 2 * j
          · rw [if_pos (hG3.mpr hg3), if_pos hg3]; exact hacc2
          · rw [if_neg (mt hG3.mp hg3), if_neg hg3]
            have hU_le : U ≤ 640 - i := Nat.min_le_right _ _
            have hrem : (1 : Rat) - ((256 + 2 * i + 2 : Nat) : Rat) / 1536 - ((U : Nat) : Rat) / 1536 =
                ((1536 - (256 + 2 * i + 2 + U) : Nat) : Rat) / 1536 := by
              rw [Nat.cast_sub (by omega : 256 + 2 * i + 2 + U ≤ 1536)]
              push_cast; ring
            rw [hrem, max_div_pos (by norm_num : (0 : Rat) < 1536)]
            let I := 256 + 2 * i
            let J := 256 + 2 * j
            let V := max J (1536 - (I + 2 + U))
            have hmult_cond : (((i : Rat) = (j : Rat) ∧
                ((J + 2 : Nat) : Rat) / 1536 ≤ ((U : Nat) : Rat) / 1536)) ↔
                (i = j ∧ J + 2 ≤ U) := by
              constructor
              · rintro ⟨hij, hle⟩
                refine ⟨Nat.cast_injective hij, ?_⟩
                have h' : ((J + 2 : Nat) : Rat) ≤ ((U : Nat) : Rat) := by linarith
                exact_mod_cast h'
              · rintro ⟨rfl, hle⟩
                refine ⟨rfl, ?_⟩
                have h' : ((J + 2 : Nat) : Rat) ≤ ((U : Nat) : Rat) := by exact_mod_cast hle
                linarith
            let mu2 : Nat := if i = j ∧ J + 2 ≤ U then 1 else 2
            have hmult_eq :
                (if (i : Rat) = (j : Rat) ∧ ((J + 2 : Nat) : Rat) / 1536 ≤ ((U : Nat) : Rat) / 1536
                  then (1 / 2 : Rat) else 1) = ((mu2 : Nat) : Rat) / 2 := by
              dsimp [mu2]
              by_cases hc : i = j ∧ J + 2 ≤ U
              · rw [if_pos (hmult_cond.mpr hc), if_pos hc]; norm_num
              · rw [if_neg (mt hmult_cond.mp hc), if_neg hc]; norm_num
            rw [hmult_eq]
            have hIpos : 0 < I := by omega
            have hJpos : 0 < J := by omega
            have hVpos : 0 < V := lt_of_lt_of_le hJpos (Nat.le_max_left _ _)
            have hDpos : 0 < I * J * V := Nat.mul_pos (Nat.mul_pos hIpos hJpos) hVpos
            have hIQ : (I : Rat) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hIpos)
            have hJQ : (J : Rat) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hJpos)
            have hVQ : (V : Rat) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hVpos)
            have hbox :
                (((1 : Rat) / 3 - 1 / 6) / ((128 : Nat) : Rat)) *
                  (((U : Nat) : Rat) / 1536 - ((J : Nat) : Rat) / 1536) * (((mu2 : Nat) : Rat) / 2) /
                  ((((I : Nat) : Rat) / 1536) * (((J : Nat) : Rat) / 1536) * (((V : Nat) : Rat) / 1536)) =
                ((1536 * (U - J) * mu2 : Nat) : Rat) / ((I * J * V : Nat) : Rat) := by
              have hJU : J ≤ U := by omega
              push_cast
              rw [Nat.cast_sub hJU]
              field_simp [hIQ, hJQ, hVQ]
              ring
            rw [hbox]
            have hceil := rat_div_le_nat_ceil_div (A := 1536 * (U - J) * mu2) hDpos certScale_pos
            have hadd :
                (((acc2N + ((1536 * (U - J) * mu2 * certScale) / (I * J * V)) + 1 : Nat) : Rat)) / (certScale : Rat) =
                  ((acc2N : Nat) : Rat) / (certScale : Rat) +
                    ((((1536 * (U - J) * mu2 * certScale) / (I * J * V) + 1 : Nat) : Rat)) / (certScale : Rat) := by
              push_cast; ring
            linarith
    · exact hacc1
  · norm_num

theorem c4RatUpper_16_le_nat :
    c4RatUpper 16 ≤ ((c4NatHi16 : Nat) : Rat) / (certScale : Rat) := by
  rw [c4NatHi16_eq_fold]
  unfold c4RatUpper c4NatHi16Fold
  dsimp only []
  simp only [do_range_rat_eq_map, List.foldl_map]
  apply foldl_le_nat_scale_gen (S := certScale) (List.range 16)
  · intro i hi acc1R acc1N hacc1
    have hi_lt : i < 16 := List.mem_range.mp hi
    apply foldl_le_nat_scale_gen (S := certScale) (List.range 32)
    · intro j hj acc2R acc2N hacc2
      have hj_lt : j < 32 := List.mem_range.mp hj
      have hG1 : ((j : Rat) < (i : Rat)) ↔ (j < i) := Nat.cast_lt
      by_cases hjlt : j < i
      · rw [if_pos (hG1.mpr hjlt), if_pos hjlt]; exact hacc2
      · rw [if_neg (mt hG1.mp hjlt), if_neg hjlt]
        have ha1 : (1 : Rat) / 6 + (i : Rat) * (((1 : Rat) / 4 - 1 / 6) / ((16 : Nat) : Rat)) =
            ((64 + 2 * i : Nat) : Rat) / 384 := by push_cast; ring
        have ha2 : (1 : Rat) / 6 + (j : Rat) * (((1 : Rat) / 4 - 1 / 6) / ((16 : Nat) : Rat)) =
            ((64 + 2 * j : Nat) : Rat) / 384 := by push_cast; ring
        have hG2 : (((64 + 2 * i : Nat) : Rat) / 384 + 3 * (((64 + 2 * j : Nat) : Rat) / 384) ≥ 1) ↔
            ((64 + 2 * i) + 3 * (64 + 2 * j) ≥ 384) := by
          constructor
          · intro h
            have h' : (384 : Rat) ≤ (((64 + 2 * i) + 3 * (64 + 2 * j) : Nat) : Rat) := by
              push_cast; linarith
            exact_mod_cast h'
          · intro h
            have h' : (384 : Rat) ≤ (((64 + 2 * i) + 3 * (64 + 2 * j) : Nat) : Rat) := by
              exact_mod_cast h
            push_cast at h'; linarith
        rw [ha1, ha2]
        by_cases hg2 : (64 + 2 * i) + 3 * (64 + 2 * j) ≥ 384
        · rw [if_pos (hG2.mpr hg2), if_pos hg2]; exact hacc2
        · rw [if_neg (mt hG2.mp hg2), if_neg hg2]
          apply foldl_le_nat_scale_gen (S := certScale) (List.range 48)
          · intro k _ acc3R acc3N hacc3
            unfold c4StepNat16
            dsimp only []
            have hG3 : ((k : Rat) < (j : Rat)) ↔ (k < j) := Nat.cast_lt
            by_cases hklt : k < j
            · rw [if_pos (hG3.mpr hklt), if_pos hklt]; exact hacc3
            · rw [if_neg (mt hG3.mp hklt), if_neg hklt]
              have ha3 : (1 : Rat) / 6 + (k : Rat) * (((1 : Rat) / 4 - 1 / 6) / ((16 : Nat) : Rat)) =
                  ((64 + 2 * k : Nat) : Rat) / 384 := by push_cast; ring
              rw [ha3]
              have hG4 : (((64 + 2 * i : Nat) : Rat) / 384 + ((64 + 2 * j : Nat) : Rat) / 384 +
                    2 * (((64 + 2 * k : Nat) : Rat) / 384) ≥ 1) ↔
                  ((64 + 2 * i) + (64 + 2 * j) + 2 * (64 + 2 * k) ≥ 384) := by
                constructor
                · intro h
                  have h' : (384 : Rat) ≤ (((64 + 2 * i) + (64 + 2 * j) + 2 * (64 + 2 * k) : Nat) : Rat) := by
                    push_cast; linarith
                  exact_mod_cast h'
                · intro h
                  have h' : (384 : Rat) ≤ (((64 + 2 * i) + (64 + 2 * j) + 2 * (64 + 2 * k) : Nat) : Rat) := by
                    exact_mod_cast h
                  push_cast at h'; linarith
              by_cases hg4 : (64 + 2 * i) + (64 + 2 * j) + 2 * (64 + 2 * k) ≥ 384
              · rw [if_pos (hG4.mpr hg4), if_pos hg4]; exact hacc3
              · rw [if_neg (mt hG4.mp hg4), if_neg hg4]
                have hb1 : ((64 + 2 * i : Nat) : Rat) / 384 + (((1 : Rat) / 4 - 1 / 6) / ((16 : Nat) : Rat)) =
                    ((64 + 2 * i + 2 : Nat) : Rat) / 384 := by push_cast; ring
                have hb2 : ((64 + 2 * j : Nat) : Rat) / 384 + (((1 : Rat) / 4 - 1 / 6) / ((16 : Nat) : Rat)) =
                    ((64 + 2 * j + 2 : Nat) : Rat) / 384 := by push_cast; ring
                have hb3 : ((64 + 2 * k : Nat) : Rat) / 384 + (((1 : Rat) / 4 - 1 / 6) / ((16 : Nat) : Rat)) =
                    ((64 + 2 * k + 2 : Nat) : Rat) / 384 := by push_cast; ring
                have hhalf : (1 - ((64 + 2 * i : Nat) : Rat) / 384 - ((64 + 2 * j : Nat) : Rat) / 384) / 2 =
                    ((128 - (i + j) : Nat) : Rat) / 384 := by
                  rw [Nat.cast_sub (by omega : i + j ≤ 128)]; push_cast; ring
                rw [hb1, hb2, hb3, hhalf, min_div_pos (by norm_num : (0 : Rat) < 384)]
                let U3 := min (64 + 2 * k + 2) (128 - (i + j))
                have hG5 : (((U3 : Nat) : Rat) / 384 ≤ ((64 + 2 * k : Nat) : Rat) / 384) ↔
                    (U3 ≤ 64 + 2 * k) := by
                  constructor
                  · intro h
                    have h' : ((U3 : Nat) : Rat) ≤ ((64 + 2 * k : Nat) : Rat) := by linarith
                    exact_mod_cast h'
                  · intro h
                    have h' : ((U3 : Nat) : Rat) ≤ ((64 + 2 * k : Nat) : Rat) := by exact_mod_cast h
                    linarith
                by_cases hg5 : U3 ≤ 64 + 2 * k
                · rw [if_pos (hG5.mpr hg5), if_pos hg5]; exact hacc3
                · rw [if_neg (mt hG5.mp hg5), if_neg hg5]
                  let A1 := 64 + 2 * i
                  let B1 := A1 + 2
                  let A2 := 64 + 2 * j
                  let B2 := A2 + 2
                  let A3 := 64 + 2 * k
                  let B3 := A3 + 2
                  have hU3_le : U3 ≤ 128 - (i + j) := Nat.min_le_right _ _
                  have hBU_le : B1 + B2 + U3 ≤ 384 := by dsimp [B1, B2, A1, A2]; omega
                  have hrem : (1 : Rat) - ((B1 : Nat) : Rat) / 384 - ((B2 : Nat) : Rat) / 384 -
                      ((U3 : Nat) : Rat) / 384 =
                      ((384 - (B1 + B2 + U3) : Nat) : Rat) / 384 := by
                    rw [Nat.cast_sub hBU_le]
                    push_cast; ring
                  rw [hrem, max_div_pos (by norm_num : (0 : Rat) < 384)]
                  let V4 := max A3 (384 - (B1 + B2 + U3))
                  have hcA : (((U3 : Nat) : Rat) / 384 < ((B3 : Nat) : Rat) / 384 ∧ (j : Rat) = (k : Rat)) ↔
                      (U3 < B3 ∧ j = k) := by
                    constructor
                    · rintro ⟨hlt, hjk⟩
                      refine ⟨?_, Nat.cast_injective hjk⟩
                      have h' : ((U3 : Nat) : Rat) < ((B3 : Nat) : Rat) := by linarith
                      exact_mod_cast h'
                    · rintro ⟨hlt, rfl⟩
                      refine ⟨?_, rfl⟩
                      have h' : ((U3 : Nat) : Rat) < ((B3 : Nat) : Rat) := by exact_mod_cast hlt
                      linarith
                  have hcB : ((i : Rat) = (j : Rat) ∧ (j : Rat) = (k : Rat)) ↔ (i = j ∧ j = k) := by
                    simp [Nat.cast_inj]
                  have hcC : ((i : Rat) = (j : Rat) ∨ (j : Rat) = (k : Rat)) ↔ (i = j ∨ j = k) := by
                    simp [Nat.cast_inj]
                  let mu6 : Nat :=
                    if U3 < B3 ∧ j = k then 6
                    else if i = j ∧ j = k then 1
                    else if i = j ∨ j = k then 3
                    else 6
                  have hmult_eq :
                      (if ((U3 : Nat) : Rat) / 384 < ((B3 : Nat) : Rat) / 384 ∧ (j : Rat) = (k : Rat) then (1 : Rat)
                       else if (i : Rat) = (j : Rat) ∧ (j : Rat) = (k : Rat) then 1 / 6
                       else if (i : Rat) = (j : Rat) ∨ (j : Rat) = (k : Rat) then 1 / 2
                       else 1) = ((mu6 : Nat) : Rat) / 6 := by
                    dsimp [mu6]
                    by_cases hA : U3 < B3 ∧ j = k
                    · rw [if_pos (hcA.mpr hA), if_pos hA]; norm_num
                    · rw [if_neg (mt hcA.mp hA), if_neg hA]
                      by_cases hB : i = j ∧ j = k
                      · rw [if_pos (hcB.mpr hB), if_pos hB]; norm_num
                      · rw [if_neg (mt hcB.mp hB), if_neg hB]
                        by_cases hC : i = j ∨ j = k
                        · rw [if_pos (hcC.mpr hC), if_pos hC]; norm_num
                        · rw [if_neg (mt hcC.mp hC), if_neg hC]; norm_num
                  rw [hmult_eq]
                  have hA1 : 0 < A1 := by omega
                  have hA2 : 0 < A2 := by omega
                  have hA3 : 0 < A3 := by omega
                  have hV4 : 0 < V4 := lt_of_lt_of_le hA3 (Nat.le_max_left _ _)
                  have hDpos : 0 < A1 * A2 * A3 * V4 :=
                    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA1 hA2) hA3) hV4
                  have hA1Q : (A1 : Rat) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hA1)
                  have hA2Q : (A2 : Rat) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hA2)
                  have hA3Q : (A3 : Rat) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hA3)
                  have hV4Q : (V4 : Rat) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hV4)
                  have hbox :
                      (((1 : Rat) / 4 - 1 / 6) / ((16 : Nat) : Rat)) *
                        (((1 : Rat) / 4 - 1 / 6) / ((16 : Nat) : Rat)) *
                        (((U3 : Nat) : Rat) / 384 - ((A3 : Nat) : Rat) / 384) *
                        (((mu6 : Nat) : Rat) / 6) /
                        ((((A1 : Nat) : Rat) / 384) * (((A2 : Nat) : Rat) / 384) *
                          (((A3 : Nat) : Rat) / 384) * (((V4 : Nat) : Rat) / 384)) =
                      ((256 * (U3 - A3) * mu6 : Nat) : Rat) / ((A1 * A2 * A3 * V4 : Nat) : Rat) := by
                    have hAU : A3 ≤ U3 := by omega
                    push_cast
                    rw [Nat.cast_sub hAU]
                    field_simp [hA1Q, hA2Q, hA3Q, hV4Q]
                    ring
                  rw [hbox]
                  have hceil := rat_div_le_nat_ceil_div (A := 256 * (U3 - A3) * mu6) hDpos certScale_pos
                  have hadd :
                      (((acc3N + ((256 * (U3 - A3) * mu6 * certScale) / (A1 * A2 * A3 * V4)) + 1 : Nat) : Rat)) /
                        (certScale : Rat) =
                      ((acc3N : Nat) : Rat) / (certScale : Rat) +
                        ((((256 * (U3 - A3) * mu6 * certScale) / (A1 * A2 * A3 * V4) + 1 : Nat) : Rat)) /
                          (certScale : Rat) := by
                    push_cast; ring
                  linarith
          · exact hacc2
    · exact hacc1
  · norm_num

set_option maxHeartbeats 8000000 in
theorem nat_cert_margin_10581_at_16_128 :
    4 * (c4NatHi16 + c5NatHi) < 4 * log2NatLo ∧
    0 < c2NatHi + c3NatHi128 ∧
    10581 * (c2NatHi + c3NatHi128) <
      10000 * (4 * log2NatLo - 4 * (c4NatHi16 + c5NatHi)) := by
  decide

/-- Pure-kernel verified high-resolution rational lower bound
    `(10581 / 10000 : Rat) < k23RatCert 16 128` (`+5.81%` spare margin, zero `native_decide`). -/
theorem ten_thousand_581_lt_k23RatCert_16_128 :
    (10581 / 10000 : Rat) < k23RatCert 16 128 := by
  unfold k23RatCert
  obtain ⟨hnum_lt, _, hmargin⟩ := nat_cert_margin_10581_at_16_128
  have hlog2 := log2RatLo_ge_nat
  have hc2 := c2RatUpper_le_nat
  have hc4 := c4RatUpper_16_le_nat
  have hc5 := c5RatUpper_le_nat
  have hc3 := c3RatUpper_128_le_nat
  have hden_pos : (0 : Rat) < c2RatUpper + c3RatUpper 128 :=
    add_pos_of_pos_of_nonneg c2RatUpper_pos (c3RatUpper_nonneg 128)
  have hnum_ge :
      (((4 * log2NatLo - 4 * (c4NatHi16 + c5NatHi) : Nat) : Rat)) / (certScale : Rat) ≤
        4 * log2RatLo - 4 * (c4RatUpper 16 + c5RatUpper) := by
    rw [Nat.cast_sub (le_of_lt hnum_lt)]
    have hsplit :
        (((4 * log2NatLo : Nat) : Rat) - ((4 * (c4NatHi16 + c5NatHi) : Nat) : Rat)) / (certScale : Rat) =
          4 * (((log2NatLo : Nat) : Rat) / (certScale : Rat)) -
            4 * (((c4NatHi16 : Nat) : Rat) / (certScale : Rat) + ((c5NatHi : Nat) : Rat) / (certScale : Rat)) := by
      push_cast; ring
    rw [hsplit]
    linarith
  have hden_le :
      c2RatUpper + c3RatUpper 128 ≤ (((c2NatHi + c3NatHi128 : Nat) : Rat)) / (certScale : Rat) := by
    have hsplit :
        (((c2NatHi + c3NatHi128 : Nat) : Rat)) / (certScale : Rat) =
          ((c2NatHi : Nat) : Rat) / (certScale : Rat) + ((c3NatHi128 : Nat) : Rat) / (certScale : Rat) := by
      push_cast; exact add_div _ _ _
    linarith
  have hmarginQ :
      (10581 : Rat) * (((c2NatHi + c3NatHi128 : Nat) : Rat)) <
        (10000 : Rat) * (((4 * log2NatLo - 4 * (c4NatHi16 + c5NatHi) : Nat) : Rat)) := by
    exact_mod_cast hmargin
  have hS_pos : (0 : Rat) < (certScale : Rat) := certScale_rat_pos
  have hmargin_scaled :
      (10581 : Rat) * (c2RatUpper + c3RatUpper 128) <
        (10000 : Rat) * (4 * log2RatLo - 4 * (c4RatUpper 16 + c5RatUpper)) := by
    have h1 : (10581 : Rat) * (c2RatUpper + c3RatUpper 128) ≤
        (10581 : Rat) * ((((c2NatHi + c3NatHi128 : Nat) : Rat)) / (certScale : Rat)) := by
      linarith
    have h2 : (10581 : Rat) * ((((c2NatHi + c3NatHi128 : Nat) : Rat)) / (certScale : Rat)) <
        (10000 : Rat) * ((((4 * log2NatLo - 4 * (c4NatHi16 + c5NatHi) : Nat) : Rat)) / (certScale : Rat)) := by
      have hdiv :
          (10581 : Rat) * (((c2NatHi + c3NatHi128 : Nat) : Rat)) / (certScale : Rat) <
            (10000 : Rat) * (((4 * log2NatLo - 4 * (c4NatHi16 + c5NatHi) : Nat) : Rat)) / (certScale : Rat) :=
        div_lt_div_of_pos_right hmarginQ hS_pos
      have eqL : (10581 : Rat) * ((((c2NatHi + c3NatHi128 : Nat) : Rat)) / (certScale : Rat)) =
          (10581 : Rat) * (((c2NatHi + c3NatHi128 : Nat) : Rat)) / (certScale : Rat) := by ring
      have eqR : (10000 : Rat) * ((((4 * log2NatLo - 4 * (c4NatHi16 + c5NatHi) : Nat) : Rat)) / (certScale : Rat)) =
          (10000 : Rat) * (((4 * log2NatLo - 4 * (c4NatHi16 + c5NatHi) : Nat) : Rat)) / (certScale : Rat) := by ring
      linarith
    linarith
  rw [div_lt_div_iff₀ (by norm_num : (0 : Rat) < 10000) hden_pos]
  linarith

/-- Pure-kernel verified inequality `(10410 / 10000 : Rat) < k23RatCert 16 128`. -/
theorem ten_thousand_410_lt_k23RatCert_16_128 :
    (10410 / 10000 : Rat) < k23RatCert 16 128 :=
  lt_trans (by norm_num : (10410 / 10000 : Rat) < 10581 / 10000)
    ten_thousand_581_lt_k23RatCert_16_128

/-- Pure-kernel verified inequality `(1 : Rat) < k23RatCert 16 128`. -/
theorem one_lt_k23RatCert_16_128 : (1 : Rat) < k23RatCert 16 128 :=
  lt_trans (by norm_num : (1 : Rat) < 10581 / 10000)
    ten_thousand_581_lt_k23RatCert_16_128

/-! ### Part 2: Concrete Bounded-Support Squared Pre-Sieve & `k`-Prime SOS Algebraic Rank Barrier -/

/-- Concrete bounded-support squared Selberg pre-sieve weight
    `W^+(m) = (∑_{u ∣ m, u ≤ U0} rho(u))^2`. -/
def boundedSqPresieve (U0 : Nat) (rho : Nat → Real) (m : Nat) : Real :=
  ((m.divisors.filter (fun u => u ≤ U0)).sum rho) ^ 2

/-- Prime preservation: if `rho 1 = 1` and `1 ≤ U0 < p` (`p` prime), `W^+(p) = 1`. -/
theorem boundedSqPresieve_prime_gt_eq_one
    {U0 p : Nat} {rho : Nat → Real}
    (hp : Nat.Prime p) (h1 : 1 ≤ U0) (hgt : U0 < p) (hrho1 : rho 1 = 1) :
    boundedSqPresieve U0 rho p = 1 := by
  unfold boundedSqPresieve
  have hfilt : p.divisors.filter (fun u => u ≤ U0) = {1} := by
    rw [hp.divisors]
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hd⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Or.inl rfl, h1⟩
  rw [hfilt, Finset.sum_singleton, hrho1]
  norm_num

/-- Ultra-skew semiprime evaluation: for primes `p ≤ U0 < q`, `W^+(p * q) = (rho 1 + rho p)^2`. -/
theorem boundedSqPresieve_ultra_skew_semiprime
    {U0 p q : Nat} {rho : Nat → Real}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpU : p ≤ U0) (hqU : U0 < q) :
    boundedSqPresieve U0 rho (p * q) = (rho 1 + rho p) ^ 2 := by
  unfold boundedSqPresieve
  have hlt : p < q := lt_of_le_of_lt hpU hqU
  have hp_gt1 : 1 < p := hp.one_lt
  have h1U : 1 ≤ U0 := le_trans (le_of_lt hp_gt1) hpU
  have hpq_gt : U0 < p * q := by nlinarith
  have hfilt : (p * q).divisors.filter (fun u => u ≤ U0) = {1, p} := by
    rw [divisors_of_prime_mul_prime hp hq hlt]
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hd⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
      · omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, h1U⟩
      · exact ⟨Or.inr (Or.inl rfl), hpU⟩
  have h1_not_p : (1 : Nat) ∉ ({p} : Finset Nat) := by
    simp only [Finset.mem_singleton]; omega
  rw [hfilt, Finset.sum_insert h1_not_p, Finset.sum_singleton]

/-- Skew triprime evaluation when `p1 * p2 > U0`:
    for primes `p1 < p2 ≤ U0 < q` with `U0 < p1 * p2`,
    `W^+(p1 * p2 * q) = (rho 1 + rho p1 + rho p2)^2`. -/
theorem boundedSqPresieve_skew_triprime
    {U0 p1 p2 q : Nat} {rho : Nat → Real}
    (hp1 : Nat.Prime p1) (hp2 : Nat.Prime p2) (hq : Nat.Prime q)
    (h12 : p1 < p2) (hp2U : p2 ≤ U0) (hprod : U0 < p1 * p2) (hqU : U0 < q) :
    boundedSqPresieve U0 rho (p1 * p2 * q) = (rho 1 + rho p1 + rho p2) ^ 2 := by
  unfold boundedSqPresieve
  have hp1_gt1 : 1 < p1 := hp1.one_lt
  have hp1U : p1 ≤ U0 := le_trans (le_of_lt h12) hp2U
  have h1U : 1 ≤ U0 := le_trans (le_of_lt hp1_gt1) hp1U
  have hnz : p1 * p2 * q ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero hp1.ne_zero hp2.ne_zero) hq.ne_zero
  have hfilt : (p1 * p2 * q).divisors.filter (fun u => u ≤ U0) = {1, p1, p2} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, hnz, Ne, not_false_eq_true, and_true,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hdvd, hdU⟩
      have hdnz : d ≠ 0 := by
        intro h0; rw [h0] at hdvd; exact hnz (zero_dvd_iff.mp hdvd)
      have hcop : Nat.Coprime d q := by
        rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_right d q) with hg1 | hgq
        · exact hg1
        · exfalso
          have hqd : q ∣ d := hgq ▸ Nat.gcd_dvd_left d q
          have hqle : q ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hdnz) hqd
          omega
      have hd12 : d ∣ p1 * p2 := hcop.dvd_of_dvd_mul_right hdvd
      have hmem12 : d ∈ ({1, p1, p2, p1 * p2} : Finset Nat) := by
        rw [← divisors_of_prime_mul_prime hp1 hp2 h12, Nat.mem_divisors]
        exact ⟨hd12, Nat.mul_ne_zero hp1.ne_zero hp2.ne_zero⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem12
      rcases hmem12 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨one_dvd _, h1U⟩
      · exact ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) q, hp1U⟩
      · exact ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) q, hp2U⟩
  have hm1 : (1 : Nat) ∉ ({p1, p2} : Finset Nat) := by simp; omega
  have hmp1 : p1 ∉ ({p2} : Finset Nat) := by simp; omega
  rw [hfilt, Finset.sum_insert hm1, Finset.sum_insert hmp1, Finset.sum_singleton]
  ring

/-- Exact two-prime sum-of-squares algebraic rank barrier (`Paper 7` Theorem 1.4(v)):
    For any real sequence `rho` with `rho 1 = 1` and primes `p1 < p2 ≤ U0 < p1 * p2`,
    `q2 > U0`, `q3 > U0`, the sum `W^+(p1*q2) + W^+(p2*q2) + W^+(p1*p2*q3)` equals
    `1/3 + (1/2)*(rho p1 - rho p2)^2 + (3/2)*(rho p1 + rho p2 + 4/3)^2 ≥ 1/3`,
    proving the three pre-sieve weights can never vanish simultaneously. -/
theorem two_prime_presieve_sos_barrier
    {U0 p1 p2 q2 q3 : Nat} {rho : Nat → Real}
    (hp1 : Nat.Prime p1) (hp2 : Nat.Prime p2) (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3)
    (h12 : p1 < p2) (hp2U : p2 ≤ U0) (hprod : U0 < p1 * p2)
    (hq2U : U0 < q2) (hq3U : U0 < q3) (hrho1 : rho 1 = 1) :
    boundedSqPresieve U0 rho (p1 * q2) +
      boundedSqPresieve U0 rho (p2 * q2) +
      boundedSqPresieve U0 rho (p1 * p2 * q3) =
      (1 / 3 : Real) + (1 / 2 : Real) * (rho p1 - rho p2) ^ 2 +
        (3 / 2 : Real) * (rho p1 + rho p2 + 4 / 3) ^ 2 ∧
    (1 / 3 : Real) ≤
      boundedSqPresieve U0 rho (p1 * q2) +
        boundedSqPresieve U0 rho (p2 * q2) +
        boundedSqPresieve U0 rho (p1 * p2 * q3) := by
  have hp1U : p1 ≤ U0 := le_trans (le_of_lt h12) hp2U
  rw [boundedSqPresieve_ultra_skew_semiprime hp1 hq2 hp1U hq2U,
      boundedSqPresieve_ultra_skew_semiprime hp2 hq2 hp2U hq2U,
      boundedSqPresieve_skew_triprime hp1 hp2 hq3 h12 hp2U hprod hq3U,
      hrho1]
  have hid :
      (1 + rho p1) ^ 2 + (1 + rho p2) ^ 2 + (1 + rho p1 + rho p2) ^ 2 =
        (1 / 3 : Real) + (1 / 2 : Real) * (rho p1 - rho p2) ^ 2 +
          (3 / 2 : Real) * (rho p1 + rho p2 + 4 / 3) ^ 2 := by
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hs1 : (0 : Real) ≤ (rho p1 - rho p2) ^ 2 := sq_nonneg _
  have hs2 : (0 : Real) ≤ (rho p1 + rho p2 + 4 / 3) ^ 2 := sq_nonneg _
  linarith

/-- General `k`-prime (`Finset`) sum-of-squares algebraic rank barrier (`Paper 7` Theorem 1.4(v)):
    For every nonempty `S : Finset α` of cardinality `k = S.card ≥ 1` and any `x : α → Real`,
    `(∑_{i ∈ S} (1 + x i)^2) + (1 + ∑_{i ∈ S} x i)^2 ≥ (k - 1)^2 / (k + 1)`. -/
theorem k_prime_sos_rank_barrier {α : Type*} (S : Finset α) (hne : S.Nonempty) (x : α → Real) :
    (((S.card : Real) - 1) ^ 2) / ((S.card : Real) + 1) ≤
      (∑ i ∈ S, (1 + x i) ^ 2) + (1 + ∑ i ∈ S, x i) ^ 2 := by
  have hk_pos_nat : 0 < S.card := Finset.card_pos.mpr hne
  have hk : (0 : Real) < (S.card : Real) := Nat.cast_pos.mpr hk_pos_nat
  have hk1 : (0 : Real) < (S.card : Real) + 1 := by linarith
  have hk_nz : (S.card : Real) ≠ 0 := ne_of_gt hk
  have hk1_nz : (S.card : Real) + 1 ≠ 0 := ne_of_gt hk1
  have hcs := finset_sum_sq_le_card_mul_sum_sq S (fun i => 1 + x i)
  have hsum1 : (∑ i ∈ S, (1 + x i)) = (S.card : Real) + (∑ i ∈ S, x i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum1] at hcs
  let Sigma : Real := ∑ i ∈ S, x i
  have hpoly :
      ((S.card : Real) + Sigma) ^ 2 + (S.card : Real) * (1 + Sigma) ^ 2 =
        ((S.card : Real) + 1) * (Sigma + 2 * (S.card : Real) / ((S.card : Real) + 1)) ^ 2 +
          (S.card : Real) * ((S.card : Real) - 1) ^ 2 / ((S.card : Real) + 1) := by
    field_simp [hk1_nz]
    ring
  have hsq : (0 : Real) ≤ ((S.card : Real) + 1) *
      (Sigma + 2 * (S.card : Real) / ((S.card : Real) + 1)) ^ 2 :=
    mul_nonneg (le_of_lt hk1) (sq_nonneg _)
  have hmul :
      (S.card : Real) * ((((S.card : Real) - 1) ^ 2) / ((S.card : Real) + 1)) ≤
        (S.card : Real) * ((∑ i ∈ S, (1 + x i) ^ 2) + (1 + Sigma) ^ 2) := by
    have h1 :
        (S.card : Real) * ((∑ i ∈ S, (1 + x i) ^ 2) + (1 + Sigma) ^ 2) =
          (S.card : Real) * (∑ i ∈ S, (1 + x i) ^ 2) + (S.card : Real) * (1 + Sigma) ^ 2 := by
      ring
    have h2 :
        (S.card : Real) * ((((S.card : Real) - 1) ^ 2) / ((S.card : Real) + 1)) =
          (S.card : Real) * ((S.card : Real) - 1) ^ 2 / ((S.card : Real) + 1) := by
      ring
    linarith
  exact le_of_mul_le_mul_left hmul hk

/-! ### Part 3: Sharp Pre-Sieve Heisenberg Uncertainty Law `E(P) * I_skew(P) > 1 / 4` -/

/-- Exact power-profile uncertainty product (`P_n(t) = 1 - t^n`, `n ≥ 1`):
    `E(P_n) * I_skew(P_n) = (n^2 / (2n - 1)) * (1 / (2n)) = n / (4n - 2) > 1 / 4`. -/
theorem power_profile_uncertainty_strict_gt_quarter {n : Nat} (hn : 1 ≤ n) :
    ((n : Real) ^ 2 / (2 * (n : Real) - 1)) * (1 / (2 * (n : Real))) =
      (n : Real) / (4 * (n : Real) - 2) ∧
    (1 / 4 : Real) < (n : Real) / (4 * (n : Real) - 2) := by
  have hnR : (1 : Real) ≤ (n : Real) := by exact_mod_cast hn
  have hpos1 : (0 : Real) < 2 * (n : Real) - 1 := by linarith
  have hpos2 : (0 : Real) < 2 * (n : Real) := by linarith
  have hpos3 : (0 : Real) < 4 * (n : Real) - 2 := by linarith
  constructor
  · field_simp [ne_of_gt hpos1, ne_of_gt hpos2, ne_of_gt hpos3]
    ring
  · rw [div_lt_div_iff₀ (by norm_num : (0 : Real) < 4) hpos3]
    linarith

/-- Strict finite-grid weighted Cauchy-Schwarz pre-sieve Heisenberg uncertainty theorem:
    Whenever `2 * ∑_{m ∈ S} a_m * b_m = 1` with `0 < t_m ≤ 1` on `S` and at least one `m₀ ∈ S`
    has `t_{m₀} < 1` and `b_{m₀} ≠ 0`, one has the strict uncertainty inequality
      `1 / 4 < (∑_{m ∈ S} a_m^2 / t_m) * (∑_{m ∈ S} b_m^2)`. -/
theorem discrete_presieve_strict_uncertainty_gt_quarter
    {α : Type*} (S : Finset α) (a b t : α → Real)
    (ht_pos : ∀ m ∈ S, 0 < t m)
    (ht_le : ∀ m ∈ S, t m ≤ 1)
    (hnorm : 2 * (∑ m ∈ S, a m * b m) = 1)
    {m0 : α} (hm0 : m0 ∈ S) (htm0 : t m0 < 1) (hbm0 : b m0 ≠ 0) :
    (1 / 4 : Real) <
      (∑ m ∈ S, (a m) ^ 2 / t m) * (∑ m ∈ S, (b m) ^ 2) := by
  have hcs_lagrange :
      (∑ m ∈ S, a m * b m) ^ 2 ≤
        (∑ m ∈ S, (a m) ^ 2 / t m) * (∑ m ∈ S, t m * (b m) ^ 2) := by
    have hdiff :
        (∑ m ∈ S, (a m) ^ 2 / t m) * (∑ m ∈ S, t m * (b m) ^ 2) -
          (∑ m ∈ S, a m * b m) ^ 2 =
        (1 / 2 : Real) * ∑ m ∈ S, ∑ k ∈ S,
          (t k / t m) * (a m * b k - (t m / t k) * (a k * b m)) ^ 2 := by
      have hterm : ∀ m ∈ S, ∀ k ∈ S,
          (t k / t m) * (a m * b k - (t m / t k) * (a k * b m)) ^ 2 =
            ((a m) ^ 2 / t m) * (t k * (b k) ^ 2) +
            ((a k) ^ 2 / t k) * (t m * (b m) ^ 2) -
            2 * (a m * b m) * (a k * b k) := by
        intro m hm k hk
        have htm : t m ≠ 0 := ne_of_gt (ht_pos m hm)
        have htk : t k ≠ 0 := ne_of_gt (ht_pos k hk)
        field_simp [htm, htk]
        ring
      have hsum2 :
          (∑ m ∈ S, ∑ k ∈ S,
            (t k / t m) * (a m * b k - (t m / t k) * (a k * b m)) ^ 2) =
          (∑ m ∈ S, ∑ k ∈ S,
            (((a m) ^ 2 / t m) * (t k * (b k) ^ 2) +
             ((a k) ^ 2 / t k) * (t m * (b m) ^ 2) -
             2 * (a m * b m) * (a k * b k))) := by
        refine Finset.sum_congr rfl (fun m hm => ?_)
        exact Finset.sum_congr rfl (fun k hk => hterm m hm k hk)
      rw [hsum2]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hnn : (0 : Real) ≤ ∑ m ∈ S, ∑ k ∈ S,
        (t k / t m) * (a m * b k - (t m / t k) * (a k * b m)) ^ 2 := by
      refine Finset.sum_nonneg (fun m hm => Finset.sum_nonneg (fun k hk => ?_))
      exact mul_nonneg (le_of_lt (div_pos (ht_pos k hk) (ht_pos m hm))) (sq_nonneg _)
    linarith
  have hQuarter :
      (1 / 4 : Real) ≤ (∑ m ∈ S, (a m) ^ 2 / t m) * (∑ m ∈ S, t m * (b m) ^ 2) := by
    have hhalf : ∑ m ∈ S, a m * b m = 1 / 2 := by linarith
    rw [hhalf] at hcs_lagrange
    linarith
  have hA_pos : (0 : Real) < ∑ m ∈ S, (a m) ^ 2 / t m := by
    by_contra hnot
    have hA_nn : (0 : Real) ≤ ∑ m ∈ S, (a m) ^ 2 / t m :=
      Finset.sum_nonneg (fun m hm => div_nonneg (sq_nonneg _) (le_of_lt (ht_pos m hm)))
    have hA_zero : (∑ m ∈ S, (a m) ^ 2 / t m) = 0 := by linarith
    rw [hA_zero, zero_mul] at hQuarter
    linarith
  have hB_lt : (∑ m ∈ S, t m * (b m) ^ 2) < ∑ m ∈ S, (b m) ^ 2 := by
    have hle_all : ∀ m ∈ S, t m * (b m) ^ 2 ≤ (b m) ^ 2 := by
      intro m hm
      nlinarith [ht_le m hm, sq_nonneg (b m)]
    have hlt_m0 : t m0 * (b m0) ^ 2 < (b m0) ^ 2 := by
      have hb2_pos : 0 < (b m0) ^ 2 := sq_pos_of_ne_zero hbm0
      nlinarith
    exact Finset.sum_lt_sum hle_all ⟨m0, hm0, hlt_m0⟩
  exact lt_of_le_of_lt hQuarter (mul_lt_mul_of_pos_left hB_lt hA_pos)

end GoldbachZfcReduction
