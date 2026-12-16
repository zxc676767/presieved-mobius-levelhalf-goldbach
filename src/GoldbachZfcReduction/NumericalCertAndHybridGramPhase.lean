/-
Module 19: Pure-Kernel Proof of `10394 / 10000 < k23RatCert 8 64`,
Coprime 3-Cycle Halasz-Poisson Gauss-Reciprocity Phase Collapse, and Exact Semiprime Sign
Dichotomy & Super-`Y` Prime-Fiber Divisor Invariance of `K_UV`
Formalizes in the Lean 4 v4.15.0 + Mathlib4 kernel with zero placeholders and zero `native_decide`:
  1. Direction 1: Fixed-scale (`S = 10^9`) pure-`Nat` floor/ceiling envelopes for `log2RatLo`,
     `c2RatUpper`, `c4RatUpper 8`, `c5RatUpper`, and `c3RatUpper 64`, proving inside the kernel
       `(10394 / 10000 : Rat) < k23RatCert 8 64` and `(1 : Rat) < k23RatCert 8 64`.
  2. Direction 2: Exact resonant 3-cycle triangle congruences (`m1*q3 + m2*q1 + m3*q2 = 0`
     implies `m3*q2 ≡ -m1*q3 (mod q1)`, `m1*q3 ≡ -m2*q1 (mod q2)`, `m2*q1 ≡ -m3*q2 (mod q3)`)
     and Gauss-sum parity-sign cancellation `(e1*e2*e3) / ((e1*q1)*(e2*q2)*(e3*q3)) = 1/(q1*q2*q3)`.
  3. Direction 3: Closed-form evaluation of `K_UV U V Y (q1 * q2)` on all semiprimes `q1 < q2`,
     proving universal strict negativity `K_UV U V Y (q1 * q2) < 0` across ALL `U`-rough
     semiprimes (`U < q1 < q2`, `V < q2`), strict positivity on ultra-skew semiprimes
     (`q1 ≤ U ≤ V ≤ Y < q2`), bilateral `U`-rough semiprime strict positivity, and super-`Y`
     prime-fiber divisor invariance `{d ∣ p * m' : d ≤ Y} = {d ∣ m' : d ≤ Y}` (`p > Y`).
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import GoldbachZfcReduction.SimplexCertificate
import GoldbachZfcReduction.CompositeKernel
import GoldbachZfcReduction.BilateralCompositeAndShortBlocks
import GoldbachZfcReduction.RoughFinsetPartitionAndMinZdCert

open scoped BigOperators
open ArithmeticFunction

namespace GoldbachZfcReduction

/-! ### Part 1: Pure-Kernel Certificate `10394 / 10000 < k23RatCert 8 64` -/

def certScale : Nat := 1000000000

lemma certScale_pos : 0 < certScale := by decide

lemma certScale_rat_pos : (0 : Rat) < (certScale : Rat) := by
  unfold certScale; norm_num

lemma nat_floor_div_le_rat_div {A D S : Nat} (hD : 0 < D) (hS : 0 < S) :
    (((A * S) / D : Nat) : Rat) / (S : Rat) ≤ (A : Rat) / (D : Rat) := by
  have hmul : ((A * S) / D) * D ≤ A * S := Nat.div_mul_le_self (A * S) D
  have hmulQ : (((A * S) / D : Nat) : Rat) * (D : Rat) ≤ (A : Rat) * (S : Rat) := by
    exact_mod_cast hmul
  have hDQ : (0 : Rat) < (D : Rat) := Nat.cast_pos.mpr hD
  have hSQ : (0 : Rat) < (S : Rat) := Nat.cast_pos.mpr hS
  rw [div_le_div_iff₀ hSQ hDQ]
  linarith

lemma rat_div_le_nat_ceil_div {A D S : Nat} (hD : 0 < D) (hS : 0 < S) :
    (A : Rat) / (D : Rat) ≤ (((A * S) / D + 1 : Nat) : Rat) / (S : Rat) := by
  have hdiv : D * ((A * S) / D) + (A * S) % D = A * S := Nat.div_add_mod (A * S) D
  have hmod : (A * S) % D < D := Nat.mod_lt (A * S) hD
  have hle : A * S ≤ ((A * S) / D + 1) * D := by
    calc
      A * S = D * ((A * S) / D) + (A * S) % D := hdiv.symm
      _ ≤ D * ((A * S) / D) + D := Nat.add_le_add_left (le_of_lt hmod) _
      _ = ((A * S) / D + 1) * D := by ring
  have hleQ : (A : Rat) * (S : Rat) ≤ (((A * S) / D + 1 : Nat) : Rat) * (D : Rat) := by
    exact_mod_cast hle
  have hDQ : (0 : Rat) < (D : Rat) := Nat.cast_pos.mpr hD
  have hSQ : (0 : Rat) < (S : Rat) := Nat.cast_pos.mpr hS
  rw [div_le_div_iff₀ hDQ hSQ]
  linarith

lemma list_flatMap_singleton_rat :
    ∀ (l : List Nat), (l.flatMap fun a => [(a : Rat)]) = l.map (fun a : Nat => (a : Rat))
  | [] => rfl
  | a :: tl => by simp [list_flatMap_singleton_rat tl]

lemma do_range_rat_eq_map (n : Nat) :
    (do let a ← List.range n; pure (a : Rat)) = (List.range n).map (fun a : Nat => (a : Rat)) := by
  simpa using list_flatMap_singleton_rat (List.range n)

lemma foldl_ge_nat_scale {S : Nat} (L : List Nat)
    (tR : Nat → Rat) (tN : Nat → Nat)
    (ht : ∀ x ∈ L, ((tN x : Nat) : Rat) / (S : Rat) ≤ tR x) :
    ∀ (accR : Rat) (accN : Nat),
      ((accN : Nat) : Rat) / (S : Rat) ≤ accR →
        ((L.foldl (fun a x => a + tN x) accN : Nat) : Rat) / (S : Rat) ≤
          L.foldl (fun a x => a + tR x) accR := by
  induction L with
  | nil => intro accR accN h; exact h
  | cons a tl ih =>
    intro accR accN h
    apply ih (fun x hx => ht x (List.mem_cons_of_mem a hx))
    have hta : ((tN a : Nat) : Rat) / (S : Rat) ≤ tR a := ht a (List.mem_cons_self a tl)
    have hsum : (((accN + tN a : Nat) : Rat)) / (S : Rat) =
        ((accN : Nat) : Rat) / (S : Rat) + ((tN a : Nat) : Rat) / (S : Rat) := by
      push_cast
      exact add_div _ _ _
    linarith

lemma foldl_le_nat_scale_gen {S : Nat} (L : List Nat)
    (fR : Rat → Nat → Rat) (fN : Nat → Nat → Nat)
    (hstep : ∀ x ∈ L, ∀ (accR : Rat) (accN : Nat),
      accR ≤ ((accN : Nat) : Rat) / (S : Rat) →
        fR accR x ≤ ((fN accN x : Nat) : Rat) / (S : Rat)) :
    ∀ (accR : Rat) (accN : Nat),
      accR ≤ ((accN : Nat) : Rat) / (S : Rat) →
        L.foldl fR accR ≤ ((L.foldl fN accN : Nat) : Rat) / (S : Rat) := by
  induction L with
  | nil => intro accR accN h; exact h
  | cons a tl ih =>
    intro accR accN h
    exact ih (fun x hx => hstep x (List.mem_cons_of_mem a hx))
      (fR accR a) (fN accN a) (hstep a (List.mem_cons_self a tl) accR accN h)

lemma min_div_pos {a b : Nat} {D : Rat} (hD : 0 < D) :
    min ((a : Rat) / D) ((b : Rat) / D) = ((min a b : Nat) : Rat) / D := by
  rcases le_total a b with hab | hba
  · have hQ : (a : Rat) / D ≤ (b : Rat) / D :=
      div_le_div_of_nonneg_right (by exact_mod_cast hab) (le_of_lt hD)
    rw [min_eq_left hQ, min_eq_left hab]
  · have hQ : (b : Rat) / D ≤ (a : Rat) / D :=
      div_le_div_of_nonneg_right (by exact_mod_cast hba) (le_of_lt hD)
    rw [min_eq_right hQ, min_eq_right hba]

lemma max_div_pos {a b : Nat} {D : Rat} (hD : 0 < D) :
    max ((a : Rat) / D) ((b : Rat) / D) = ((max a b : Nat) : Rat) / D := by
  rcases le_total a b with hab | hba
  · have hQ : (a : Rat) / D ≤ (b : Rat) / D :=
      div_le_div_of_nonneg_right (by exact_mod_cast hab) (le_of_lt hD)
    rw [max_eq_right hQ, max_eq_right hab]
  · have hQ : (b : Rat) / D ≤ (a : Rat) / D :=
      div_le_div_of_nonneg_right (by exact_mod_cast hba) (le_of_lt hD)
    rw [max_eq_left hQ, max_eq_left hba]

/-- Structural-recursion balanced binary tree sum over `[lo, lo + len)` so kernel `decide`
    evaluates sums of 64-192 terms in O(log len) stack depth instead of O(len) spine depth. -/
def bTreeSum : Nat → (Nat → Nat) → Nat → Nat → Nat
  | 0, f, lo, len => (List.range len).foldl (fun acc d => acc + f (lo + d)) 0
  | depth + 1, f, lo, len =>
      let m := len / 2
      bTreeSum depth f lo m + bTreeSum depth f (lo + m) (len - m)

lemma foldl_add_shift {α : Type} (L : List α) (g : α → Nat) (init : Nat) :
    L.foldl (fun acc x => acc + g x) init = init + L.foldl (fun acc x => acc + g x) 0 := by
  induction L generalizing init with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons]
    rw [ih (init + g x), ih (0 + g x)]
    omega

lemma foldl_add_range_split (f : Nat → Nat) (lo a : Nat) :
    ∀ (b init : Nat),
      (List.range (a + b)).foldl (fun acc d => acc + f (lo + d)) init =
        (List.range b).foldl (fun acc d => acc + f (lo + a + d))
          ((List.range a).foldl (fun acc d => acc + f (lo + d)) init)
  | 0, init => by simp
  | b + 1, init => by
      rw [← Nat.add_assoc a b 1, List.range_succ, List.range_succ,
          List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, foldl_add_range_split f lo a b init]
      have hidx : lo + (a + b) = lo + a + b := by omega
      rw [hidx]

lemma bTreeSum_eq_foldl (f : Nat → Nat) :
    ∀ (depth lo len : Nat),
      bTreeSum depth f lo len = (List.range len).foldl (fun acc d => acc + f (lo + d)) 0
  | 0, _, _ => rfl
  | depth + 1, lo, len => by
      simp only [bTreeSum]
      have hsplit : len = (len / 2) + (len - len / 2) := by omega
      rw [bTreeSum_eq_foldl f depth lo (len / 2),
          bTreeSum_eq_foldl f depth (lo + len / 2) (len - len / 2)]
      conv_rhs => rw [hsplit]
      rw [foldl_add_range_split f lo (len / 2) (len - len / 2) 0]
      exact (foldl_add_shift (List.range (len - len / 2)) (fun d => f (lo + len / 2 + d)) _).symm

lemma bTreeSum_zero_eq_foldl (depth : Nat) (f : Nat → Nat) (len : Nat) :
    bTreeSum depth f 0 len = (List.range len).foldl (fun acc d => acc + f d) 0 := by
  simpa using bTreeSum_eq_foldl f depth 0 len

def log2NatLo : Nat :=
  (List.range 10).foldl
    (fun acc k => acc + (2 * certScale) / ((2 * k + 1) * (3 ^ (2 * k + 1)))) 0

def log2NatHi : Nat :=
  (List.range 10).foldl
    (fun acc k => acc + ((2 * certScale) / ((2 * k + 1) * (3 ^ (2 * k + 1))) + 1)) 0 +
  ((18 * certScale) / (168 * (3 ^ 21)) + 1)

def c2NatHi : Nat :=
  let log54Hi := (List.range 6).foldl
    (fun acc k => acc + ((2 * certScale) / ((2 * k + 1) * (9 ^ (2 * k + 1))) + 1)) 0
  2 * log2NatHi + log54Hi + ((162 * certScale) / (1040 * (9 ^ 13)) + 1)

def c5NatHi : Nat := certScale / 576 + 1

def c3StepNat (acc2 i j : Nat) : Nat :=
  if j < i then acc2 else
  let I := 128 + 2 * i
  let J := 128 + 2 * j
  if I + 2 * J ≥ 768 then acc2 else
  let U := min (J + 2) (320 - i)
  if U ≤ J then acc2 else
  let V := max J (768 - (I + 2 + U))
  let mu2 := if i = j ∧ J + 2 ≤ U then 1 else 2
  acc2 + ((768 * (U - J) * mu2) * certScale) / (I * J * V) + 1

def c3RowHi (i : Nat) : Nat :=
  bTreeSum 8 (fun j => c3StepNat 0 i j) 0 192

def c3NatHi64 : Nat :=
  bTreeSum 6 c3RowHi 0 64

def c3NatHi64Fold : Nat :=
  (List.range 64).foldl (fun acc1 i =>
    (List.range 192).foldl (fun acc2 j => c3StepNat acc2 i j) acc1) 0

lemma c3StepNat_add (acc1 acc2 i j : Nat) :
    c3StepNat (acc1 + acc2) i j = acc1 + c3StepNat acc2 i j := by
  unfold c3StepNat
  dsimp only []
  by_cases h1 : j < i
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 128 + 2 * i + 2 * (128 + 2 * j) ≥ 768
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : min (128 + 2 * j + 2) (320 - i) ≤ 128 + 2 * j
      · simp [h3]
      · simp only [h3, ↓reduceIte]
        omega

lemma c3NatHi64_eq_fold : c3NatHi64 = c3NatHi64Fold := by
  unfold c3NatHi64 c3NatHi64Fold c3RowHi
  rw [bTreeSum_zero_eq_foldl]
  have hrow : ∀ (acc1 i : Nat),
      acc1 + bTreeSum 8 (fun j => c3StepNat 0 i j) 0 192 =
        (List.range 192).foldl (fun acc2 j => c3StepNat acc2 i j) acc1 := by
    intro acc1 i
    rw [bTreeSum_zero_eq_foldl, ← foldl_add_shift]
    have hfn : (fun acc2 j => acc2 + c3StepNat 0 i j) = (fun acc2 j => c3StepNat acc2 i j) := by
      funext acc2 j
      simpa using (c3StepNat_add acc2 0 i j).symm
    rw [hfn]
  have hfnOuter :
      (fun acc1 i => acc1 + bTreeSum 8 (fun j => c3StepNat 0 i j) 0 192) =
        (fun acc1 i => (List.range 192).foldl (fun acc2 j => c3StepNat acc2 i j) acc1) := by
    funext acc1 i
    exact hrow acc1 i
  rw [hfnOuter]

def c4StepNat (acc3 i j k : Nat) : Nat :=
  if k < j then acc3 else
  let A1 := 32 + 2 * i
  let B1 := A1 + 2
  let A2 := 32 + 2 * j
  let B2 := A2 + 2
  let A3 := 32 + 2 * k
  let B3 := A3 + 2
  if A1 + A2 + 2 * A3 ≥ 192 then acc3 else
  let U3 := min B3 (64 - (i + j))
  if U3 ≤ A3 then acc3 else
  let mu6 :=
    if U3 < B3 ∧ j = k then 6
    else if i = j ∧ j = k then 1
    else if i = j ∨ j = k then 3
    else 6
  let V4 := max A3 (192 - (B1 + B2 + U3))
  acc3 + ((128 * (U3 - A3) * mu6) * certScale) / (A1 * A2 * A3 * V4) + 1

def c4RowIJ (i j : Nat) : Nat :=
  if j < i then 0
  else if (32 + 2 * i) + 3 * (32 + 2 * j) ≥ 192 then 0
  else bTreeSum 5 (fun k => c4StepNat 0 i j k) 0 24

def c4RowI (i : Nat) : Nat :=
  bTreeSum 4 (c4RowIJ i) 0 16

def c4NatHi8 : Nat :=
  bTreeSum 3 c4RowI 0 8

def c4NatHi8Fold : Nat :=
  (List.range 8).foldl (fun acc1 i =>
    let A1 := 32 + 2 * i
    (List.range 16).foldl (fun acc2 j =>
      if j < i then acc2 else
      let A2 := 32 + 2 * j
      if A1 + 3 * A2 ≥ 192 then acc2 else
      (List.range 24).foldl (fun acc3 k => c4StepNat acc3 i j k) acc2
    ) acc1
  ) 0

lemma c4StepNat_add (acc1 acc2 i j k : Nat) :
    c4StepNat (acc1 + acc2) i j k = acc1 + c4StepNat acc2 i j k := by
  unfold c4StepNat
  dsimp only []
  by_cases h1 : k < j
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (32 + 2 * i) + (32 + 2 * j) + 2 * (32 + 2 * k) ≥ 192
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : min (32 + 2 * k + 2) (64 - (i + j)) ≤ 32 + 2 * k
      · simp [h3]
      · simp only [h3, ↓reduceIte]
        omega

lemma c4NatHi8_eq_fold : c4NatHi8 = c4NatHi8Fold := by
  unfold c4NatHi8 c4NatHi8Fold c4RowI
  rw [bTreeSum_zero_eq_foldl]
  have hfnOuter :
      (fun acc1 i => acc1 + bTreeSum 4 (c4RowIJ i) 0 16) =
        (fun acc1 i =>
          (List.range 16).foldl (fun acc2 j =>
            if j < i then acc2
            else if (32 + 2 * i) + 3 * (32 + 2 * j) ≥ 192 then acc2
            else (List.range 24).foldl (fun acc3 k => c4StepNat acc3 i j k) acc2) acc1) := by
    funext acc1 i
    rw [bTreeSum_zero_eq_foldl, ← foldl_add_shift]
    have hfnMid :
        (fun acc2 j => acc2 + c4RowIJ i j) =
          (fun acc2 j =>
            if j < i then acc2
            else if (32 + 2 * i) + 3 * (32 + 2 * j) ≥ 192 then acc2
            else (List.range 24).foldl (fun acc3 k => c4StepNat acc3 i j k) acc2) := by
      funext acc2 j
      unfold c4RowIJ
      by_cases h1 : j < i
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : (32 + 2 * i) + 3 * (32 + 2 * j) ≥ 192
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          rw [bTreeSum_zero_eq_foldl, ← foldl_add_shift]
          have hfnIn :
              (fun acc3 k => acc3 + c4StepNat 0 i j k) = (fun acc3 k => c4StepNat acc3 i j k) := by
            funext acc3 k
            simpa using (c4StepNat_add acc3 0 i j k).symm
          rw [hfnIn]
    rw [hfnMid]
  rw [hfnOuter]

theorem log2RatLo_ge_nat : ((log2NatLo : Nat) : Rat) / (certScale : Rat) ≤ log2RatLo := by
  unfold log2NatLo log2RatLo
  apply foldl_ge_nat_scale (List.range 10)
  · intro k _
    have hD : 0 < (2 * k + 1) * (3 ^ (2 * k + 1)) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by decide : 0 < 3))
    have h1 := nat_floor_div_le_rat_div (A := 2) hD certScale_pos
    simpa [Nat.cast_mul] using h1
  · norm_num

theorem log2RatHi_le_nat : log2RatHi ≤ ((log2NatHi : Nat) : Rat) / (certScale : Rat) := by
  unfold log2RatHi log2NatHi log2RatLo
  have hfold :
      (List.range 10).foldl
        (fun acc k => acc + (2 : Rat) / (((2 * k + 1 : Nat) : Rat) * ((3 ^ (2 * k + 1) : Nat) : Rat))) 0 ≤
      (((List.range 10).foldl
        (fun acc k => acc + ((2 * certScale) / ((2 * k + 1) * (3 ^ (2 * k + 1))) + 1)) 0 : Nat) : Rat) /
        (certScale : Rat) := by
    apply foldl_le_nat_scale_gen (List.range 10)
    · intro k _ accR accN hacc
      have hD : 0 < (2 * k + 1) * (3 ^ (2 * k + 1)) :=
        Nat.mul_pos (by omega) (Nat.pow_pos (by decide : 0 < 3))
      have ht := rat_div_le_nat_ceil_div (A := 2) hD certScale_pos
      have ht' : (2 : Rat) / (((2 * k + 1 : Nat) : Rat) * ((3 ^ (2 * k + 1) : Nat) : Rat)) ≤
          ((((2 * certScale) / ((2 * k + 1) * (3 ^ (2 * k + 1))) + 1 : Nat) : Rat)) / (certScale : Rat) := by
        simpa [Nat.cast_mul] using ht
      have hadd :
          (((accN + ((2 * certScale) / ((2 * k + 1) * (3 ^ (2 * k + 1))) + 1) : Nat) : Rat)) / (certScale : Rat) =
            ((accN : Nat) : Rat) / (certScale : Rat) +
              ((((2 * certScale) / ((2 * k + 1) * (3 ^ (2 * k + 1))) + 1 : Nat) : Rat)) / (certScale : Rat) := by
        push_cast; exact add_div _ _ _
      linarith
    · norm_num
  have htailD : 0 < 168 * (3 ^ 21) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0 < 3))
  have htail := rat_div_le_nat_ceil_div (A := 18) htailD certScale_pos
  have hsum :
      ((((List.range 10).foldl
            (fun acc k => acc + ((2 * certScale) / ((2 * k + 1) * (3 ^ (2 * k + 1))) + 1)) 0 +
          ((18 * certScale) / (168 * (3 ^ 21)) + 1) : Nat) : Rat)) / (certScale : Rat) =
        (((List.range 10).foldl
            (fun acc k => acc + ((2 * certScale) / ((2 * k + 1) * (3 ^ (2 * k + 1))) + 1)) 0 : Nat) : Rat) /
          (certScale : Rat) +
        ((((18 * certScale) / (168 * (3 ^ 21)) + 1 : Nat) : Rat)) / (certScale : Rat) := by
    push_cast; exact add_div _ _ _
  linarith

theorem c2RatUpper_le_nat : c2RatUpper ≤ ((c2NatHi : Nat) : Rat) / (certScale : Rat) := by
  unfold c2RatUpper c2NatHi
  dsimp only []
  have h2 : log2RatHi ≤ ((log2NatHi : Nat) : Rat) / (certScale : Rat) := log2RatHi_le_nat
  have h54 :
      (List.range 6).foldl
        (fun acc k => acc + (2 : Rat) / (((2 * k + 1 : Nat) : Rat) * ((9 ^ (2 * k + 1) : Nat) : Rat))) 0 ≤
      (((List.range 6).foldl
        (fun acc k => acc + ((2 * certScale) / ((2 * k + 1) * (9 ^ (2 * k + 1))) + 1)) 0 : Nat) : Rat) /
        (certScale : Rat) := by
    apply foldl_le_nat_scale_gen (List.range 6)
    · intro k _ accR accN hacc
      have hD : 0 < (2 * k + 1) * (9 ^ (2 * k + 1)) :=
        Nat.mul_pos (by omega) (Nat.pow_pos (by decide : 0 < 9))
      have ht := rat_div_le_nat_ceil_div (A := 2) hD certScale_pos
      have ht' : (2 : Rat) / (((2 * k + 1 : Nat) : Rat) * ((9 ^ (2 * k + 1) : Nat) : Rat)) ≤
          ((((2 * certScale) / ((2 * k + 1) * (9 ^ (2 * k + 1))) + 1 : Nat) : Rat)) / (certScale : Rat) := by
        simpa [Nat.cast_mul] using ht
      have hadd :
          (((accN + ((2 * certScale) / ((2 * k + 1) * (9 ^ (2 * k + 1))) + 1) : Nat) : Rat)) / (certScale : Rat) =
            ((accN : Nat) : Rat) / (certScale : Rat) +
              ((((2 * certScale) / ((2 * k + 1) * (9 ^ (2 * k + 1))) + 1 : Nat) : Rat)) / (certScale : Rat) := by
        push_cast; exact add_div _ _ _
      linarith
    · norm_num
  have hremD : 0 < 1040 * (9 ^ 13) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0 < 9))
  have hrem := rat_div_le_nat_ceil_div (A := 162) hremD certScale_pos
  have hsplit :
      (((2 * log2NatHi +
          (List.range 6).foldl
            (fun acc k => acc + ((2 * certScale) / ((2 * k + 1) * (9 ^ (2 * k + 1))) + 1)) 0 +
          ((162 * certScale) / (1040 * (9 ^ 13)) + 1) : Nat) : Rat)) / (certScale : Rat) =
        2 * (((log2NatHi : Nat) : Rat) / (certScale : Rat)) +
        (((List.range 6).foldl
            (fun acc k => acc + ((2 * certScale) / ((2 * k + 1) * (9 ^ (2 * k + 1))) + 1)) 0 : Nat) : Rat) /
          (certScale : Rat) +
        ((((162 * certScale) / (1040 * (9 ^ 13)) + 1 : Nat) : Rat)) / (certScale : Rat) := by
    push_cast; ring
  linarith

theorem c5RatUpper_le_nat : c5RatUpper ≤ ((c5NatHi : Nat) : Rat) / (certScale : Rat) := by
  unfold c5RatUpper c5NatHi
  have h := rat_div_le_nat_ceil_div (A := 1) (D := 576) (by decide) certScale_pos
  simpa using h

theorem c3RatUpper_64_le_nat : c3RatUpper 64 ≤ ((c3NatHi64 : Nat) : Rat) / (certScale : Rat) := by
  rw [c3NatHi64_eq_fold]
  unfold c3RatUpper c3NatHi64Fold
  dsimp only []
  simp only [do_range_rat_eq_map, List.foldl_map]
  apply foldl_le_nat_scale_gen (S := certScale) (List.range 64)
  · intro i hi acc1R acc1N hacc1
    have hi_lt : i < 64 := List.mem_range.mp hi
    apply foldl_le_nat_scale_gen (S := certScale) (List.range 192)
    · intro j _ acc2R acc2N hacc2
      unfold c3StepNat
      dsimp only []
      have hG1 : ((j : Rat) < (i : Rat)) ↔ (j < i) := Nat.cast_lt
      by_cases hjlt : j < i
      · rw [if_pos (hG1.mpr hjlt), if_pos hjlt]; exact hacc2
      · rw [if_neg (mt hG1.mp hjlt), if_neg hjlt]
        have ha1 : (1 : Rat) / 6 + (i : Rat) * (((1 : Rat) / 3 - 1 / 6) / ((64 : Nat) : Rat)) =
            ((128 + 2 * i : Nat) : Rat) / 768 := by push_cast; ring
        have ha2 : (1 : Rat) / 6 + (j : Rat) * (((1 : Rat) / 3 - 1 / 6) / ((64 : Nat) : Rat)) =
            ((128 + 2 * j : Nat) : Rat) / 768 := by push_cast; ring
        have hG2 : (((128 + 2 * i : Nat) : Rat) / 768 + 2 * (((128 + 2 * j : Nat) : Rat) / 768) ≥ 1) ↔
            (128 + 2 * i + 2 * (128 + 2 * j) ≥ 768) := by
          constructor
          · intro h
            have h' : (768 : Rat) ≤ ((128 + 2 * i + 2 * (128 + 2 * j) : Nat) : Rat) := by
              push_cast; linarith
            exact_mod_cast h'
          · intro h
            have h' : (768 : Rat) ≤ ((128 + 2 * i + 2 * (128 + 2 * j) : Nat) : Rat) := by
              exact_mod_cast h
            push_cast at h'; linarith
        rw [ha1, ha2]
        by_cases hg2 : 128 + 2 * i + 2 * (128 + 2 * j) ≥ 768
        · rw [if_pos (hG2.mpr hg2), if_pos hg2]; exact hacc2
        · rw [if_neg (mt hG2.mp hg2), if_neg hg2]
          have hb1 : ((128 + 2 * i : Nat) : Rat) / 768 + (((1 : Rat) / 3 - 1 / 6) / ((64 : Nat) : Rat)) =
              ((128 + 2 * i + 2 : Nat) : Rat) / 768 := by push_cast; ring
          have hb2 : ((128 + 2 * j : Nat) : Rat) / 768 + (((1 : Rat) / 3 - 1 / 6) / ((64 : Nat) : Rat)) =
              ((128 + 2 * j + 2 : Nat) : Rat) / 768 := by push_cast; ring
          have hhalf : (1 - ((128 + 2 * i : Nat) : Rat) / 768) / 2 =
              ((320 - i : Nat) : Rat) / 768 := by
            rw [Nat.cast_sub (by omega : i ≤ 320)]; push_cast; ring
          rw [hb1, hb2, hhalf, min_div_pos (by norm_num : (0 : Rat) < 768)]
          let U := min (128 + 2 * j + 2) (320 - i)
          have hG3 : (((U : Nat) : Rat) / 768 ≤ ((128 + 2 * j : Nat) : Rat) / 768) ↔
              (U ≤ 128 + 2 * j) := by
            constructor
            · intro h
              have h' : ((U : Nat) : Rat) ≤ ((128 + 2 * j : Nat) : Rat) := by linarith
              exact_mod_cast h'
            · intro h
              have h' : ((U : Nat) : Rat) ≤ ((128 + 2 * j : Nat) : Rat) := by exact_mod_cast h
              linarith
          by_cases hg3 : U ≤ 128 + 2 * j
          · rw [if_pos (hG3.mpr hg3), if_pos hg3]; exact hacc2
          · rw [if_neg (mt hG3.mp hg3), if_neg hg3]
            have hU_le : U ≤ 320 - i := Nat.min_le_right _ _
            have hrem : (1 : Rat) - ((128 + 2 * i + 2 : Nat) : Rat) / 768 - ((U : Nat) : Rat) / 768 =
                ((768 - (128 + 2 * i + 2 + U) : Nat) : Rat) / 768 := by
              rw [Nat.cast_sub (by omega : 128 + 2 * i + 2 + U ≤ 768)]
              push_cast; ring
            rw [hrem, max_div_pos (by norm_num : (0 : Rat) < 768)]
            let I := 128 + 2 * i
            let J := 128 + 2 * j
            let V := max J (768 - (I + 2 + U))
            have hmult_cond : (((i : Rat) = (j : Rat) ∧
                ((J + 2 : Nat) : Rat) / 768 ≤ ((U : Nat) : Rat) / 768)) ↔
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
                (if (i : Rat) = (j : Rat) ∧ ((J + 2 : Nat) : Rat) / 768 ≤ ((U : Nat) : Rat) / 768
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
                (((1 : Rat) / 3 - 1 / 6) / ((64 : Nat) : Rat)) *
                  (((U : Nat) : Rat) / 768 - ((J : Nat) : Rat) / 768) * (((mu2 : Nat) : Rat) / 2) /
                  ((((I : Nat) : Rat) / 768) * (((J : Nat) : Rat) / 768) * (((V : Nat) : Rat) / 768)) =
                ((768 * (U - J) * mu2 : Nat) : Rat) / ((I * J * V : Nat) : Rat) := by
              have hJU : J ≤ U := by omega
              push_cast
              rw [Nat.cast_sub hJU]
              field_simp [hIQ, hJQ, hVQ]
              ring
            rw [hbox]
            have hceil := rat_div_le_nat_ceil_div (A := 768 * (U - J) * mu2) hDpos certScale_pos
            have hadd :
                (((acc2N + ((768 * (U - J) * mu2 * certScale) / (I * J * V)) + 1 : Nat) : Rat)) / (certScale : Rat) =
                  ((acc2N : Nat) : Rat) / (certScale : Rat) +
                    ((((768 * (U - J) * mu2 * certScale) / (I * J * V) + 1 : Nat) : Rat)) / (certScale : Rat) := by
              push_cast; ring
            linarith
    · exact hacc1
  · norm_num

theorem c4RatUpper_8_le_nat : c4RatUpper 8 ≤ ((c4NatHi8 : Nat) : Rat) / (certScale : Rat) := by
  rw [c4NatHi8_eq_fold]
  unfold c4RatUpper c4NatHi8Fold
  dsimp only []
  simp only [do_range_rat_eq_map, List.foldl_map]
  apply foldl_le_nat_scale_gen (S := certScale) (List.range 8)
  · intro i hi acc1R acc1N hacc1
    have hi_lt : i < 8 := List.mem_range.mp hi
    apply foldl_le_nat_scale_gen (S := certScale) (List.range 16)
    · intro j hj acc2R acc2N hacc2
      have hj_lt : j < 16 := List.mem_range.mp hj
      have hG1 : ((j : Rat) < (i : Rat)) ↔ (j < i) := Nat.cast_lt
      by_cases hjlt : j < i
      · rw [if_pos (hG1.mpr hjlt), if_pos hjlt]; exact hacc2
      · rw [if_neg (mt hG1.mp hjlt), if_neg hjlt]
        have ha1 : (1 : Rat) / 6 + (i : Rat) * (((1 : Rat) / 4 - 1 / 6) / ((8 : Nat) : Rat)) =
            ((32 + 2 * i : Nat) : Rat) / 192 := by push_cast; ring
        have ha2 : (1 : Rat) / 6 + (j : Rat) * (((1 : Rat) / 4 - 1 / 6) / ((8 : Nat) : Rat)) =
            ((32 + 2 * j : Nat) : Rat) / 192 := by push_cast; ring
        have hG2 : (((32 + 2 * i : Nat) : Rat) / 192 + 3 * (((32 + 2 * j : Nat) : Rat) / 192) ≥ 1) ↔
            ((32 + 2 * i) + 3 * (32 + 2 * j) ≥ 192) := by
          constructor
          · intro h
            have h' : (192 : Rat) ≤ (((32 + 2 * i) + 3 * (32 + 2 * j) : Nat) : Rat) := by
              push_cast; linarith
            exact_mod_cast h'
          · intro h
            have h' : (192 : Rat) ≤ (((32 + 2 * i) + 3 * (32 + 2 * j) : Nat) : Rat) := by
              exact_mod_cast h
            push_cast at h'; linarith
        rw [ha1, ha2]
        by_cases hg2 : (32 + 2 * i) + 3 * (32 + 2 * j) ≥ 192
        · rw [if_pos (hG2.mpr hg2), if_pos hg2]; exact hacc2
        · rw [if_neg (mt hG2.mp hg2), if_neg hg2]
          apply foldl_le_nat_scale_gen (S := certScale) (List.range 24)
          · intro k _ acc3R acc3N hacc3
            unfold c4StepNat
            dsimp only []
            have hG3 : ((k : Rat) < (j : Rat)) ↔ (k < j) := Nat.cast_lt
            by_cases hklt : k < j
            · rw [if_pos (hG3.mpr hklt), if_pos hklt]; exact hacc3
            · rw [if_neg (mt hG3.mp hklt), if_neg hklt]
              have ha3 : (1 : Rat) / 6 + (k : Rat) * (((1 : Rat) / 4 - 1 / 6) / ((8 : Nat) : Rat)) =
                  ((32 + 2 * k : Nat) : Rat) / 192 := by push_cast; ring
              rw [ha3]
              have hG4 : (((32 + 2 * i : Nat) : Rat) / 192 + ((32 + 2 * j : Nat) : Rat) / 192 +
                    2 * (((32 + 2 * k : Nat) : Rat) / 192) ≥ 1) ↔
                  ((32 + 2 * i) + (32 + 2 * j) + 2 * (32 + 2 * k) ≥ 192) := by
                constructor
                · intro h
                  have h' : (192 : Rat) ≤ (((32 + 2 * i) + (32 + 2 * j) + 2 * (32 + 2 * k) : Nat) : Rat) := by
                    push_cast; linarith
                  exact_mod_cast h'
                · intro h
                  have h' : (192 : Rat) ≤ (((32 + 2 * i) + (32 + 2 * j) + 2 * (32 + 2 * k) : Nat) : Rat) := by
                    exact_mod_cast h
                  push_cast at h'; linarith
              by_cases hg4 : (32 + 2 * i) + (32 + 2 * j) + 2 * (32 + 2 * k) ≥ 192
              · rw [if_pos (hG4.mpr hg4), if_pos hg4]; exact hacc3
              · rw [if_neg (mt hG4.mp hg4), if_neg hg4]
                have hb1 : ((32 + 2 * i : Nat) : Rat) / 192 + (((1 : Rat) / 4 - 1 / 6) / ((8 : Nat) : Rat)) =
                    ((32 + 2 * i + 2 : Nat) : Rat) / 192 := by push_cast; ring
                have hb2 : ((32 + 2 * j : Nat) : Rat) / 192 + (((1 : Rat) / 4 - 1 / 6) / ((8 : Nat) : Rat)) =
                    ((32 + 2 * j + 2 : Nat) : Rat) / 192 := by push_cast; ring
                have hb3 : ((32 + 2 * k : Nat) : Rat) / 192 + (((1 : Rat) / 4 - 1 / 6) / ((8 : Nat) : Rat)) =
                    ((32 + 2 * k + 2 : Nat) : Rat) / 192 := by push_cast; ring
                have hhalf : (1 - ((32 + 2 * i : Nat) : Rat) / 192 - ((32 + 2 * j : Nat) : Rat) / 192) / 2 =
                    ((64 - (i + j) : Nat) : Rat) / 192 := by
                  rw [Nat.cast_sub (by omega : i + j ≤ 64)]; push_cast; ring
                rw [hb1, hb2, hb3, hhalf, min_div_pos (by norm_num : (0 : Rat) < 192)]
                let U3 := min (32 + 2 * k + 2) (64 - (i + j))
                have hG5 : (((U3 : Nat) : Rat) / 192 ≤ ((32 + 2 * k : Nat) : Rat) / 192) ↔
                    (U3 ≤ 32 + 2 * k) := by
                  constructor
                  · intro h
                    have h' : ((U3 : Nat) : Rat) ≤ ((32 + 2 * k : Nat) : Rat) := by linarith
                    exact_mod_cast h'
                  · intro h
                    have h' : ((U3 : Nat) : Rat) ≤ ((32 + 2 * k : Nat) : Rat) := by exact_mod_cast h
                    linarith
                by_cases hg5 : U3 ≤ 32 + 2 * k
                · rw [if_pos (hG5.mpr hg5), if_pos hg5]; exact hacc3
                · rw [if_neg (mt hG5.mp hg5), if_neg hg5]
                  let A1 := 32 + 2 * i
                  let B1 := A1 + 2
                  let A2 := 32 + 2 * j
                  let B2 := A2 + 2
                  let A3 := 32 + 2 * k
                  let B3 := A3 + 2
                  have hU3_le : U3 ≤ 64 - (i + j) := Nat.min_le_right _ _
                  have hBU_le : B1 + B2 + U3 ≤ 192 := by dsimp [B1, B2, A1, A2]; omega
                  have hrem : (1 : Rat) - ((B1 : Nat) : Rat) / 192 - ((B2 : Nat) : Rat) / 192 -
                      ((U3 : Nat) : Rat) / 192 =
                      ((192 - (B1 + B2 + U3) : Nat) : Rat) / 192 := by
                    rw [Nat.cast_sub hBU_le]
                    push_cast; ring
                  rw [hrem, max_div_pos (by norm_num : (0 : Rat) < 192)]
                  let V4 := max A3 (192 - (B1 + B2 + U3))
                  have hcA : (((U3 : Nat) : Rat) / 192 < ((B3 : Nat) : Rat) / 192 ∧ (j : Rat) = (k : Rat)) ↔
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
                      (if ((U3 : Nat) : Rat) / 192 < ((B3 : Nat) : Rat) / 192 ∧ (j : Rat) = (k : Rat) then (1 : Rat)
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
                      (((1 : Rat) / 4 - 1 / 6) / ((8 : Nat) : Rat)) *
                        (((1 : Rat) / 4 - 1 / 6) / ((8 : Nat) : Rat)) *
                        (((U3 : Nat) : Rat) / 192 - ((A3 : Nat) : Rat) / 192) *
                        (((mu6 : Nat) : Rat) / 6) /
                        ((((A1 : Nat) : Rat) / 192) * (((A2 : Nat) : Rat) / 192) *
                          (((A3 : Nat) : Rat) / 192) * (((V4 : Nat) : Rat) / 192)) =
                      ((128 * (U3 - A3) * mu6 : Nat) : Rat) / ((A1 * A2 * A3 * V4 : Nat) : Rat) := by
                    have hAU : A3 ≤ U3 := by omega
                    push_cast
                    rw [Nat.cast_sub hAU]
                    field_simp [hA1Q, hA2Q, hA3Q, hV4Q]
                    ring
                  rw [hbox]
                  have hceil := rat_div_le_nat_ceil_div (A := 128 * (U3 - A3) * mu6) hDpos certScale_pos
                  have hadd :
                      (((acc3N + ((128 * (U3 - A3) * mu6 * certScale) / (A1 * A2 * A3 * V4)) + 1 : Nat) : Rat)) /
                        (certScale : Rat) =
                      ((acc3N : Nat) : Rat) / (certScale : Rat) +
                        ((((128 * (U3 - A3) * mu6 * certScale) / (A1 * A2 * A3 * V4) + 1 : Nat) : Rat)) /
                          (certScale : Rat) := by
                    push_cast; ring
                  linarith
          · exact hacc2
    · exact hacc1
  · norm_num

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem nat_cert_margin_10394 :
    4 * (c4NatHi8 + c5NatHi) < 4 * log2NatLo ∧
    0 < c2NatHi + c3NatHi64 ∧
    10394 * (c2NatHi + c3NatHi64) <
      10000 * (4 * log2NatLo - 4 * (c4NatHi8 + c5NatHi)) := by
  decide

/-- Pure-kernel verified explicit rational lower bound `(10394 / 10000 : Rat) < k23RatCert 8 64`
    (zero `native_decide`). -/
theorem ten_thousand_394_lt_k23RatCert : (10394 / 10000 : Rat) < k23RatCert 8 64 := by
  unfold k23RatCert
  obtain ⟨hnum_lt, hdenN_pos, hmargin⟩ := nat_cert_margin_10394
  have hlog2 := log2RatLo_ge_nat
  have hc2 := c2RatUpper_le_nat
  have hc4 := c4RatUpper_8_le_nat
  have hc5 := c5RatUpper_le_nat
  have hc3 := c3RatUpper_64_le_nat
  have hden_pos : (0 : Rat) < c2RatUpper + c3RatUpper 64 :=
    add_pos_of_pos_of_nonneg c2RatUpper_pos (c3RatUpper_nonneg 64)
  have hnum_ge :
      (((4 * log2NatLo - 4 * (c4NatHi8 + c5NatHi) : Nat) : Rat)) / (certScale : Rat) ≤
        4 * log2RatLo - 4 * (c4RatUpper 8 + c5RatUpper) := by
    rw [Nat.cast_sub (le_of_lt hnum_lt)]
    have hsplit :
        (((4 * log2NatLo : Nat) : Rat) - ((4 * (c4NatHi8 + c5NatHi) : Nat) : Rat)) / (certScale : Rat) =
          4 * (((log2NatLo : Nat) : Rat) / (certScale : Rat)) -
            4 * (((c4NatHi8 : Nat) : Rat) / (certScale : Rat) + ((c5NatHi : Nat) : Rat) / (certScale : Rat)) := by
      push_cast; ring
    rw [hsplit]
    linarith
  have hden_le :
      c2RatUpper + c3RatUpper 64 ≤ (((c2NatHi + c3NatHi64 : Nat) : Rat)) / (certScale : Rat) := by
    have hsplit :
        (((c2NatHi + c3NatHi64 : Nat) : Rat)) / (certScale : Rat) =
          ((c2NatHi : Nat) : Rat) / (certScale : Rat) + ((c3NatHi64 : Nat) : Rat) / (certScale : Rat) := by
      push_cast; exact add_div _ _ _
    linarith
  have hmarginQ :
      (10394 : Rat) * (((c2NatHi + c3NatHi64 : Nat) : Rat)) <
        (10000 : Rat) * (((4 * log2NatLo - 4 * (c4NatHi8 + c5NatHi) : Nat) : Rat)) := by
    exact_mod_cast hmargin
  have hS_pos : (0 : Rat) < (certScale : Rat) := certScale_rat_pos
  have hmargin_scaled :
      (10394 : Rat) * (c2RatUpper + c3RatUpper 64) <
        (10000 : Rat) * (4 * log2RatLo - 4 * (c4RatUpper 8 + c5RatUpper)) := by
    have h1 : (10394 : Rat) * (c2RatUpper + c3RatUpper 64) ≤
        (10394 : Rat) * ((((c2NatHi + c3NatHi64 : Nat) : Rat)) / (certScale : Rat)) := by
      linarith
    have h2 : (10394 : Rat) * ((((c2NatHi + c3NatHi64 : Nat) : Rat)) / (certScale : Rat)) <
        (10000 : Rat) * ((((4 * log2NatLo - 4 * (c4NatHi8 + c5NatHi) : Nat) : Rat)) / (certScale : Rat)) := by
      have hdiv :
          (10394 : Rat) * (((c2NatHi + c3NatHi64 : Nat) : Rat)) / (certScale : Rat) <
            (10000 : Rat) * (((4 * log2NatLo - 4 * (c4NatHi8 + c5NatHi) : Nat) : Rat)) / (certScale : Rat) :=
        div_lt_div_of_pos_right hmarginQ hS_pos
      have eqL : (10394 : Rat) * ((((c2NatHi + c3NatHi64 : Nat) : Rat)) / (certScale : Rat)) =
          (10394 : Rat) * (((c2NatHi + c3NatHi64 : Nat) : Rat)) / (certScale : Rat) := by ring
      have eqR : (10000 : Rat) * ((((4 * log2NatLo - 4 * (c4NatHi8 + c5NatHi) : Nat) : Rat)) / (certScale : Rat)) =
          (10000 : Rat) * (((4 * log2NatLo - 4 * (c4NatHi8 + c5NatHi) : Nat) : Rat)) / (certScale : Rat) := by ring
      linarith
    linarith
  rw [div_lt_div_iff₀ (by norm_num : (0 : Rat) < 10000) hden_pos]
  linarith

/-- Pure-kernel verified strict inequality `(1 : Rat) < k23RatCert 8 64`. -/
theorem one_lt_k23RatCert : (1 : Rat) < k23RatCert 8 64 :=
  lt_trans (by norm_num : (1 : Rat) < 10394 / 10000) ten_thousand_394_lt_k23RatCert

/-! ### Part 2: Coprime 3-Cycle Halasz-Poisson Gauss-Reciprocity Phase Collapse -/

/-- Exact resonant 3-cycle triangle divisibility law:
    Whenever `m1 * q3 + m2 * q1 + m3 * q2 = 0`, reducing modulo each of `q1, q2, q3`
    simultaneously forces `q1 ∣ (m3*q2 + m1*q3)`, `q2 ∣ (m1*q3 + m2*q1)`, `q3 ∣ (m2*q1 + m3*q2)`. -/
theorem coprime_three_cycle_resonant_divisibility
    {q1 q2 q3 m1 m2 m3 : Int}
    (htri : m1 * q3 + m2 * q1 + m3 * q2 = 0) :
    q1 ∣ (m3 * q2 + m1 * q3) ∧
    q2 ∣ (m1 * q3 + m2 * q1) ∧
    q3 ∣ (m2 * q1 + m3 * q2) := by
  refine ⟨⟨-m2, ?_⟩, ⟨-m3, ?_⟩, ⟨-m1, ?_⟩⟩ <;> linarith

/-- Modular ring (`ZMod`) form of the resonant 3-cycle phase collapse:
    `m1 * q3 + m2 * q1 + m3 * q2 = 0` forces `m3 * q2 = -(m1 * q3)` in `ZMod q1`,
    `m1 * q3 = -(m2 * q1)` in `ZMod q2`, and `m2 * q1 = -(m3 * q2)` in `ZMod q3`. -/
theorem coprime_three_cycle_zmod_neg_identities
    {q1 q2 q3 : Nat} {m1 m2 m3 : Int}
    (htri : m1 * (q3 : Int) + m2 * (q1 : Int) + m3 * (q2 : Int) = 0) :
    ((m3 : ZMod q1) * (q2 : ZMod q1) = -((m1 : ZMod q1) * (q3 : ZMod q1))) ∧
    ((m1 : ZMod q2) * (q3 : ZMod q2) = -((m2 : ZMod q2) * (q1 : ZMod q2))) ∧
    ((m2 : ZMod q3) * (q1 : ZMod q3) = -((m3 : ZMod q3) * (q2 : ZMod q3))) := by
  have h1 : ((m1 * (q3 : Int) + m2 * (q1 : Int) + m3 * (q2 : Int) : Int) : ZMod q1) = 0 := by
    rw [htri]; simp
  have h2 : ((m1 * (q3 : Int) + m2 * (q1 : Int) + m3 * (q2 : Int) : Int) : ZMod q2) = 0 := by
    rw [htri]; simp
  have h3 : ((m1 * (q3 : Int) + m2 * (q1 : Int) + m3 * (q2 : Int) : Int) : ZMod q3) = 0 := by
    rw [htri]; simp
  push_cast at h1 h2 h3
  simp only [ZMod.natCast_self, mul_zero, add_zero, zero_add] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3

/-- Exact cancellation of the three character parity signs `e_j = χ_j(-1) ∈ {±1}`
    between the resonant triangle numerator `e1 * e2 * e3` and the Gauss-sum product
    `∏_{j=1}^3 τ(χ_j) τ(conj χ_j) = (e1 * q1) * (e2 * q2) * (e3 * q3)`. -/
theorem three_cycle_gauss_parity_sign_cancellation
    {e1 e2 e3 q1 q2 q3 : Real}
    (he1 : e1 ^ 2 = 1) (he2 : e2 ^ 2 = 1) (he3 : e3 ^ 2 = 1)
    (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) (hq3 : q3 ≠ 0) :
    (e1 * e2 * e3) / ((e1 * q1) * (e2 * q2) * (e3 * q3)) = 1 / (q1 * q2 * q3) := by
  have he1_nz : e1 ≠ 0 := by intro h; rw [h] at he1; norm_num at he1
  have he2_nz : e2 ≠ 0 := by intro h; rw [h] at he2; norm_num at he2
  have he3_nz : e3 ≠ 0 := by intro h; rw [h] at he3; norm_num at he3
  field_simp [he1_nz, he2_nz, he3_nz, hq1, hq2, hq3]
  ring

/-! ### Part 3: Closed-Form Semiprime Sign Dichotomy & Super-`Y` Prime-Fiber Divisor Invariance -/

lemma divisors_of_prime_mul_prime {q1 q2 : Nat}
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hlt : q1 < q2) :
    (q1 * q2).divisors = {1, q1, q2, q1 * q2} := by
  have hnz : q1 * q2 ≠ 0 := Nat.mul_ne_zero hq1.ne_zero hq2.ne_zero
  ext d
  simp only [Nat.mem_divisors, hnz, Ne, not_false_eq_true, and_true,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hd
    rcases (Nat.dvd_prime hq1).mp (Nat.gcd_dvd_right d q1) with hg1 | hgq1
    · have hcop : Nat.Coprime d q1 := hg1
      have hd' : d ∣ q2 * q1 := by rw [Nat.mul_comm]; exact hd
      have hdq2 : d ∣ q2 := hcop.dvd_of_dvd_mul_right hd'
      rcases (Nat.dvd_prime hq2).mp hdq2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have hq1d : q1 ∣ d := hgq1 ▸ Nat.gcd_dvd_left d q1
      rcases hq1d with ⟨k, rfl⟩
      rcases hd with ⟨m, hm⟩
      have hkm : k * m = q2 := by
        apply Nat.mul_left_cancel hq1.pos
        linarith
      have hkq2 : k ∣ q2 := ⟨m, hkm.symm⟩
      rcases (Nat.dvd_prime hq2).mp hkq2 with rfl | rfl
      · simp
      · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_dvd _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact dvd_refl _

lemma properDivisors_of_prime_mul_prime {q1 q2 : Nat}
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hlt : q1 < q2) :
    (q1 * q2).properDivisors = {1, q1, q2} := by
  have h1q1 : 1 < q1 := hq1.one_lt
  have hq1_lt_prod : q1 < q1 * q2 := by nlinarith
  have hq2_lt_prod : q2 < q1 * q2 := by nlinarith
  ext d
  rw [Nat.mem_properDivisors]
  have hdiv := divisors_of_prime_mul_prime hq1 hq2 hlt
  have hpos : q1 * q2 ≠ 0 := ne_of_gt (Nat.mul_pos hq1.pos hq2.pos)
  have hiff : d ∣ q1 * q2 ↔ d ∈ ({1, q1, q2, q1 * q2} : Finset Nat) := by
    rw [← hdiv, Nat.mem_divisors]
    exact ⟨fun h => ⟨h, hpos⟩, fun h => h.1⟩
  rw [hiff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hlt_p⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, by omega⟩
    · exact ⟨Or.inr (Or.inl rfl), hq1_lt_prod⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hq2_lt_prod⟩

/-- Exact closed-form evaluation of `K_UV U V Y (q1 * q2)` on every semiprime `q1 < q2`
    (`Paper 7` Theorem 1.4(iv)(c)). -/
theorem K_UV_semiprime_closed_form {U V Y q1 q2 : Nat}
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hlt : q1 < q2)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hY : 1 ≤ Y) :
    K_UV U V Y (q1 * q2) =
      -(((if U < q1 ∧ V < q2 then (1 : Real) else 0) +
         (if U < q2 ∧ V < q1 then (1 : Real) else 0)) *
          Real.log ((q1 * q2 : Nat) : Real)) +
      (if Y < q1 then Real.log (q1 : Real) else 0) +
      (if Y < q2 then Real.log (q2 : Real) else 0) := by
  have h1q1 : 1 < q1 := hq1.one_lt
  have h1q2 : 1 < q2 := lt_trans h1q1 hlt
  have hprod_gt : q2 < q1 * q2 := by nlinarith
  unfold K_UV muIIUV superYProperSum
  rw [divisors_of_prime_mul_prime hq1 hq2 hlt, properDivisors_of_prime_mul_prime hq1 hq2 hlt]
  have hmem1 : (1 : Nat) ∉ ({q1, q2, q1 * q2} : Finset Nat) := by simp; omega
  have hmemq1 : q1 ∉ ({q2, q1 * q2} : Finset Nat) := by simp; omega
  have hmemq2 : q2 ∉ ({q1 * q2} : Finset Nat) := by simp; omega
  have hmem1p : (1 : Nat) ∉ ({q1, q2} : Finset Nat) := by simp; omega
  have hmemq1p : q1 ∉ ({q2} : Finset Nat) := by simp; omega
  simp only [Finset.sum_filter]
  rw [Finset.sum_insert hmem1, Finset.sum_insert hmemq1, Finset.sum_insert hmemq2, Finset.sum_singleton]
  rw [Finset.sum_insert hmem1p, Finset.sum_insert hmemq1p, Finset.sum_singleton]
  have hnotU1 : ¬ (U < 1) := by omega
  have hnotY1 : ¬ (Y < 1) := by omega
  have hnotV1 : ¬ (V < 1) := by omega
  have hdiv_q1 : (q1 * q2) / q1 = q2 := Nat.mul_div_right q2 hq1.pos
  have hdiv_q2 : (q1 * q2) / q2 = q1 := Nat.mul_div_left q1 hq2.pos
  have hdiv_prod : (q1 * q2) / (q1 * q2) = 1 := Nat.div_self (Nat.mul_pos hq1.pos hq2.pos)
  rw [if_neg hnotU1, if_neg hnotY1, hdiv_q1, hdiv_q2, hdiv_prod]
  have hv_one : (∑ x ∈ (1 : Nat).divisors, if V < x then moebius (q1 * q2) * moebius x else 0) = 0 := by
    have hd1 : (1 : Nat).divisors = {1} := rfl
    rw [hd1, Finset.sum_singleton, if_neg hnotV1]
  have hv_q2 : (∑ x ∈ q2.divisors, if V < x then moebius q1 * moebius x else 0) =
      if V < q2 then 1 else 0 := by
    rw [hq2.divisors, Finset.sum_insert (by simp; omega : (1 : Nat) ∉ ({q2} : Finset Nat)),
      Finset.sum_singleton, if_neg hnotV1, moebius_apply_prime hq1, moebius_apply_prime hq2]
    by_cases hVq2 : V < q2 <;> simp [hVq2]
  have hv_q1 : (∑ x ∈ q1.divisors, if V < x then moebius q2 * moebius x else 0) =
      if V < q1 then 1 else 0 := by
    rw [hq1.divisors, Finset.sum_insert (by simp; omega : (1 : Nat) ∉ ({q1} : Finset Nat)),
      Finset.sum_singleton, if_neg hnotV1, moebius_apply_prime hq2, moebius_apply_prime hq1]
    by_cases hVq1 : V < q1 <;> simp [hVq1]
  rw [hv_one, hv_q2, hv_q1, ite_self, moebius_apply_prime hq1, moebius_apply_prime hq2]
  push_cast
  by_cases hUq1 : U < q1 <;> by_cases hVq2 : V < q2 <;>
    by_cases hUq2 : U < q2 <;> by_cases hVq1 : V < q1 <;>
    by_cases hYq1 : Y < q1 <;> by_cases hYq2 : Y < q2 <;>
    simp [hUq1, hVq2, hUq2, hVq1, hYq1, hYq2] <;> ring

/-- Universal `U`-rough semiprime strict negativity:
    Whenever `1 ≤ U ≤ V ≤ Y`, `U < q1 < q2`, and `V < q2` (`Nat.Prime q1`, `Nat.Prime q2`),
    `K_UV U V Y (q1 * q2) < 0` strictly across ALL five `(V, Y)` regimes. -/
theorem K_UV_u_rough_semiprime_strict_neg {U V Y q1 q2 : Nat}
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hU : 1 ≤ U) (hUV : U ≤ V) (hVY : V ≤ Y)
    (hUq1 : U < q1) (hlt : q1 < q2) (hVq2 : V < q2) :
    K_UV U V Y (q1 * q2) < 0 := by
  rw [K_UV_semiprime_closed_form hq1 hq2 hlt hU (le_trans hU hUV) (le_trans (le_trans hU hUV) hVY)]
  have hlog1 : 0 < Real.log (q1 : Real) := Real.log_pos (by exact_mod_cast hq1.one_lt)
  have hlog2 : 0 < Real.log (q2 : Real) := Real.log_pos (by exact_mod_cast hq2.one_lt)
  have hq1_pos : (0 : Real) < (q1 : Real) := by exact_mod_cast hq1.pos
  have hq2_pos : (0 : Real) < (q2 : Real) := by exact_mod_cast hq2.pos
  have hlog_mul : Real.log ((q1 * q2 : Nat) : Real) = Real.log (q1 : Real) + Real.log (q2 : Real) := by
    push_cast
    exact Real.log_mul (ne_of_gt hq1_pos) (ne_of_gt hq2_pos)
  rw [hlog_mul, if_pos ⟨hUq1, hVq2⟩]
  have hUq2 : U < q2 := lt_trans hUq1 hlt
  by_cases hVq1 : V < q1 <;> by_cases hYq1 : Y < q1 <;> by_cases hYq2 : Y < q2
  · rw [if_pos ⟨hUq2, hVq1⟩, if_pos hYq1, if_pos hYq2]; linarith
  · exfalso; omega
  · rw [if_pos ⟨hUq2, hVq1⟩, if_neg hYq1, if_pos hYq2]; linarith
  · rw [if_pos ⟨hUq2, hVq1⟩, if_neg hYq1, if_neg hYq2]; linarith
  · exfalso; omega
  · exfalso; omega
  · rw [if_neg (by simp [hVq1]), if_neg hYq1, if_pos hYq2]; linarith
  · rw [if_neg (by simp [hVq1]), if_neg hYq1, if_neg hYq2]; linarith

/-- Ultra-skew semiprime positivity (`q1 ≤ U ≤ V ≤ Y < q2`):
    `K_UV U V Y (q1 * q2) = Real.log q2 > 0`, explaining why restricting to `U`-rough
    composites `minFac(m) > U` is both necessary and sufficient for one-sign semiprimes. -/
theorem K_UV_ultra_skew_semiprime_pos {U V Y q1 q2 : Nat}
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2)
    (hU : 1 ≤ U) (hUV : U ≤ V) (hVY : V ≤ Y)
    (hq1U : q1 ≤ U) (hYq2 : Y < q2) :
    K_UV U V Y (q1 * q2) = Real.log (q2 : Real) ∧ 0 < K_UV U V Y (q1 * q2) := by
  have hlt : q1 < q2 := by omega
  have hval : K_UV U V Y (q1 * q2) = Real.log (q2 : Real) := by
    rw [K_UV_semiprime_closed_form hq1 hq2 hlt hU (le_trans hU hUV) (le_trans (le_trans hU hUV) hVY)]
    have hc1 : ¬ (U < q1 ∧ V < q2) := by omega
    have hc2 : ¬ (U < q2 ∧ V < q1) := by omega
    have hc3 : ¬ (Y < q1) := by omega
    rw [if_neg hc1, if_neg hc2, if_neg hc3, if_pos hYq2]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  exact Real.log_pos (by exact_mod_cast hq2.one_lt)

/-- End-to-end bilateral `U`-rough semiprime strict positivity (de-axiomatizing `hKL, hKR`
    from `bilateral_collar_semiprime_pos` across ALL `U`-rough semiprime pairs). -/
theorem bilateral_u_rough_semiprime_strict_pos
    {UL VL YL UR VR YR p1 q1 p2 q2 : Nat} {WL WR : Nat → Real}
    (hp1 : Nat.Prime p1) (hq1 : Nat.Prime q1) (hp2 : Nat.Prime p2) (hq2 : Nat.Prime q2)
    (hUL : 1 ≤ UL) (hUVL : UL ≤ VL) (hVYL : VL ≤ YL)
    (hUR : 1 ≤ UR) (hUVR : UR ≤ VR) (hVYR : VR ≤ YR)
    (hUp1 : UL < p1) (hltL : p1 < q1) (hVq1 : VL < q1)
    (hUp2 : UR < p2) (hltR : p2 < q2) (hVq2 : VR < q2)
    (hWL : 0 < WL (p1 * q1)) (hWR : 0 < WR (p2 * q2)) :
    0 < bilateralCompositeSummand UL VL YL UR VR YR WL WR (p1 * q1) (p2 * q2) :=
  bilateral_collar_semiprime_pos hWL hWR
    (K_UV_u_rough_semiprime_strict_neg hp1 hq1 hUL hUVL hVYL hUp1 hltL hVq1)
    (K_UV_u_rough_semiprime_strict_neg hp2 hq2 hUR hUVR hVYR hUp2 hltR hVq2)

/-- Super-`Y` Prime-Fiber Divisor Invariance:
    Whenever `Nat.Prime p` satisfies `Y < p`, every divisor `d ∣ p * m'` with `d ≤ Y`
    satisfies `¬ (p ∣ d)` and hence divides `m'`, so
    `(p * m').divisors.filter (· ≤ Y) = m'.divisors.filter (· ≤ Y)`. -/
theorem prime_fiber_sub_Y_divisor_invariance {p Y m' : Nat}
    (hp : Nat.Prime p) (hYp : Y < p) (hm' : m' ≠ 0) :
    (p * m').divisors.filter (fun d => d ≤ Y) = m'.divisors.filter (fun d => d ≤ Y) := by
  have hpm : p * m' ≠ 0 := Nat.mul_ne_zero hp.ne_zero hm'
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, hpm, hm', Ne, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hd, hdY⟩
    refine ⟨?_, hdY⟩
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0, zero_dvd_iff] at hd
      exact hpm hd
    have hnot_pd : ¬ (p ∣ d) := by
      intro hpd
      have hle : p ≤ d := Nat.le_of_dvd hd_pos hpd
      omega
    have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hnot_pd
    exact hcop.symm.dvd_of_dvd_mul_left hd
  · rintro ⟨hd, hdY⟩
    exact ⟨dvd_mul_of_dvd_right hd p, hdY⟩

end GoldbachZfcReduction
