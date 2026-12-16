/-
Module 22: Real-Analysis `intervalIntegral` Convex-Secant Bridge, Higher-Resolution `(10, 28, 80)`
Pure-Kernel Rational Certificate (`> 1.0823`, Zero `native_decide`), Complementary Unbroken
`[2, V]` Super-Zero-Cone & Bilateral Cross-Pollution Convexity, and Sharp Mod-`q` DFT Bilinear
Dispersion on Strong Minor-Arc Sparse Farey Matrices
Formalizes in the Lean 4 v4.15.0 + Mathlib4 kernel with zero placeholders and zero `native_decide`:
  1. Direction 3A (`intervalIntegral` Convex-Secant Trapezoid Bridge):
       `intervalIntegral_inv_prod_sum_le_trapezoid` and `inner_integral_2d_inv_prod_sum_le`,
     bridging `inv_prod_sum_convex_secant` directly to Mathlib's Lebesgue `intervalIntegral`.
  2. Direction 3B (`(10, 28, 80)` Pure-Kernel Certificate `> 1.0823`):
     Unrolled-vertex (`sum2`, zero `List.range` / bitmask overhead) pure-`Bool` balanced
     binary-tree `Nat` envelopes across `19,217` active boxes (`3,507 + 10,830 + 4,880`), proving
     via pure-kernel `by decide` (`+249,999,552 > 0` integer margin):
       `(10823 / 10000 : Rat) < k23Eta320RatCert 10 28 80`.
  3. Direction 1 (Unbroken `[2, V]` Super-Zero-Cone & Bilateral Cross-Pollution Equalization):
       `boundedSqPresieve_sub_U0_triprime`, `affine_presieve_sub_U0_triprime_zero`,
       `unbroken_triprime_super_zero_cone_P1` (`W_{P_1}^+(p1*p2*q) * K_UV(p1*p2*q) = 0` for ALL
       `p1 < p2` with `p1 * p2 ≤ V` and prime `q > Y`), `quadratic_third_diff_zero`, and
       `bilateral_skew_cross_pollution_degree_equalization`.
  4. Direction 2 (Sparse Farey Window Cardinality Cap & Sharp Mod-`q` DFT Bilinear Cone Bound):
       `sparse_farey_window_card_bound` (`(J : Real) ≤ (4 * R^2) / H`) and
       `mod_q_dft_bilinear_cone_single_row_bound` / `sparse_farey_bilinear_window_sub_floor`.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.NumberTheory.Divisors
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
import GoldbachZfcReduction.EtaThreeTwentiethsAnd108Cert

open scoped BigOperators
open ArithmeticFunction

namespace GoldbachZfcReduction

/-! ### Part 1: Real-Analysis `intervalIntegral` Convex-Secant Trapezoid Bridge -/

/-- Exact symmetry identity `∫ u in a..b, (b - u) = (b - a)^2 / 2` proved directly from
    `intervalIntegral.integral_comp_sub_left` without `FundThmCalculus`. -/
lemma intervalIntegral_sub_right_eq_half_sq (a b : Real) :
    (∫ u in a..b, (b - u)) = (b - a) ^ 2 / 2 := by
  have hsym : (∫ u in a..b, (b - u)) = ∫ u in a..b, (u - a) := by
    have hcomp :=
      intervalIntegral.integral_comp_sub_left (f := fun x : Real => x - a) (a := a) (b := b) (a + b)
    have hfun : (fun x : Real => (a + b - x) - a) = (fun x : Real => b - x) := by
      funext x; ring
    have hlo : a + b - b = a := by ring
    have hhi : a + b - a = b := by ring
    rw [hfun, hlo, hhi] at hcomp
    exact hcomp
  have hi1 : IntervalIntegrable (fun u : Real => b - u) MeasureTheory.volume a b :=
    (continuous_const.sub continuous_id).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun u : Real => u - a) MeasureTheory.volume a b :=
    (continuous_id.sub continuous_const).intervalIntegrable a b
  have hsum : (∫ u in a..b, (b - u)) + (∫ u in a..b, (u - a)) = (b - a) ^ 2 := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    have hconst : (fun u : Real => (b - u) + (u - a)) = (fun _ : Real => b - a) := by
      funext u; ring
    rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

/-- Exact identity `∫ u in a..b, (u - a) = (b - a)^2 / 2`. -/
lemma intervalIntegral_sub_left_eq_half_sq (a b : Real) :
    (∫ u in a..b, (u - a)) = (b - a) ^ 2 / 2 := by
  have hsym : (∫ u in a..b, (b - u)) = ∫ u in a..b, (u - a) := by
    have hcomp :=
      intervalIntegral.integral_comp_sub_left (f := fun x : Real => x - a) (a := a) (b := b) (a + b)
    have hfun : (fun x : Real => (a + b - x) - a) = (fun x : Real => b - x) := by
      funext x; ring
    have hlo : a + b - b = a := by ring
    have hhi : a + b - a = b := by ring
    rw [hfun, hlo, hhi] at hcomp
    exact hcomp
  rw [← hsym]
  exact intervalIntegral_sub_right_eq_half_sq a b

/-- Continuity and `IntervalIntegrable` of `u ↦ 1 / (u * (C - u))` on `[a, b] ⊂ (0, C)`. -/
lemma intervalIntegrable_inv_prod_sum {a b C : Real}
    (ha : 0 < a) (hab : a ≤ b) (hbC : b < C) :
    IntervalIntegrable (fun u : Real => (1 : Real) / (u * (C - u))) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  have hden_cont : ContinuousOn (fun u : Real => u * (C - u)) (Set.Icc a b) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  apply continuousOn_const.div hden_cont
  intro u hu
  have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
  have hCu_pos : 0 < C - u := by linarith [hu.2, hbC]
  exact ne_of_gt (mul_pos hu_pos hCu_pos)

/-- Real-Analysis 1D Convex-Secant `intervalIntegral` Bridge Theorem:
    For `0 < a ≤ b < C`, the exact Lebesgue `intervalIntegral` of `1 / (u * (C - u))` over `a..b`
    is bounded above by the trapezoid endpoint average `((b - a) / 2) * (F(a) + F(b))`. -/
theorem intervalIntegral_inv_prod_sum_le_trapezoid {a b C : Real}
    (ha : 0 < a) (hab : a ≤ b) (hbC : b < C) :
    (∫ u in a..b, (1 : Real) / (u * (C - u))) ≤
      ((b - a) / 2) * ((1 : Real) / (a * (C - a)) + (1 : Real) / (b * (C - b))) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
    have haC : a < C := lt_trans hlt hbC
    let Fa : Real := (1 : Real) / (a * (C - a))
    let Fb : Real := (1 : Real) / (b * (C - b))
    let sec : Real → Real := fun u => (Fa / (b - a)) * (b - u) + (Fb / (b - a)) * (u - a)
    have hf_int : IntervalIntegrable (fun u : Real => (1 : Real) / (u * (C - u)))
        MeasureTheory.volume a b :=
      intervalIntegrable_inv_prod_sum ha hab hbC
    have hs1_int : IntervalIntegrable (fun u : Real => (Fa / (b - a)) * (b - u))
        MeasureTheory.volume a b :=
      (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable a b
    have hs2_int : IntervalIntegrable (fun u : Real => (Fb / (b - a)) * (u - a))
        MeasureTheory.volume a b :=
      (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b
    have hsec_int : IntervalIntegrable sec MeasureTheory.volume a b := hs1_int.add hs2_int
    have hmono : (∫ u in a..b, (1 : Real) / (u * (C - u))) ≤ ∫ u in a..b, sec u := by
      apply intervalIntegral.integral_mono_on hab hf_int hsec_int
      intro u hu
      let theta : Real := (u - a) / (b - a)
      have ht0 : 0 ≤ theta := div_nonneg (sub_nonneg.mpr hu.1) (le_of_lt hba_pos)
      have ht1 : theta ≤ 1 := by
        rw [div_le_one hba_pos]; linarith [hu.2]
      have hu_comb : (1 - theta) * a + theta * b = u := by
        dsimp [theta]; field_simp [hba_ne]; ring
      have hsec_pt := inv_prod_compl_convex_secant ha (lt_trans ha hlt) haC hbC ht0 ht1
      dsimp only [] at hsec_pt
      rw [hu_comb] at hsec_pt
      have hsec_eq : (1 - theta) / (a * (C - a)) + theta / (b * (C - b)) = sec u := by
        dsimp [sec, Fa, Fb, theta]
        field_simp [hba_ne]
        ring
      linarith
    have hsec_eval : (∫ u in a..b, sec u) = ((b - a) / 2) * (Fa + Fb) := by
      dsimp [sec]
      rw [intervalIntegral.integral_add hs1_int hs2_int,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          intervalIntegral_sub_right_eq_half_sq,
          intervalIntegral_sub_left_eq_half_sq]
      field_simp [hba_ne]
      ring
    linarith

/-- Pointwise 2D inner `intervalIntegral` upper bound on `[a1, b1] × [a2, b2]` (`b1 + b2 < 1`):
    for every `u1 ∈ [a1, b1]`, integrating `1 / (u1 * u2 * (1 - u1 - u2))` over `u2 ∈ a2..b2`
    is bounded by the two-endpoint average in `u2`. -/
theorem inner_integral_2d_inv_prod_sum_le {a1 b1 a2 b2 u1 : Real}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (hab2 : a2 ≤ b2) (hsum : b1 + b2 < 1)
    (hu1 : u1 ∈ Set.Icc a1 b1) :
    (∫ u2 in a2..b2, (1 : Real) / (u1 * u2 * (1 - u1 - u2))) ≤
      ((b2 - a2) / 2) *
        ((1 : Real) / (u1 * a2 * (1 - u1 - a2)) + (1 : Real) / (u1 * b2 * (1 - u1 - b2))) := by
  have hu1_pos : 0 < u1 := lt_of_lt_of_le ha1 hu1.1
  have hb2C : b2 < 1 - u1 := by linarith [hu1.2, hsum]
  have hrew :
      (fun u2 : Real => (1 : Real) / (u1 * u2 * (1 - u1 - u2))) =
        (fun u2 : Real => ((1 : Real) / u1) * ((1 : Real) / (u2 * ((1 - u1) - u2)))) := by
    funext u2
    have hmul : u1 * (u2 * (1 - u1 - u2)) = u1 * u2 * (1 - u1 - u2) := by ring
    rw [one_div_mul_one_div, hmul]
  rw [hrew, intervalIntegral.integral_const_mul]
  have h1d := intervalIntegral_inv_prod_sum_le_trapezoid ha2 hab2 hb2C
  have hinv_nn : 0 ≤ (1 : Real) / u1 := div_nonneg zero_le_one (le_of_lt hu1_pos)
  have hmul := mul_le_mul_of_nonneg_left h1d hinv_nn
  have halg :
      ((1 : Real) / u1) *
        (((b2 - a2) / 2) * ((1 : Real) / (a2 * ((1 - u1) - a2)) + (1 : Real) / (b2 * ((1 - u1) - b2)))) =
      ((b2 - a2) / 2) *
        ((1 : Real) / (u1 * a2 * (1 - u1 - a2)) + (1 : Real) / (u1 * b2 * (1 - u1 - b2))) := by
    have h1 : ((1 : Real) / u1) * ((1 : Real) / (a2 * ((1 - u1) - a2))) =
        (1 : Real) / (u1 * a2 * (1 - u1 - a2)) := by
      rw [one_div_mul_one_div]
      have : u1 * (a2 * (1 - u1 - a2)) = u1 * a2 * (1 - u1 - a2) := by ring
      rw [this]
    have h2 : ((1 : Real) / u1) * ((1 : Real) / (b2 * ((1 - u1) - b2))) =
        (1 : Real) / (u1 * b2 * (1 - u1 - b2)) := by
      rw [one_div_mul_one_div]
      have : u1 * (b2 * (1 - u1 - b2)) = u1 * b2 * (1 - u1 - b2) := by ring
      rw [this]
    calc ((1 : Real) / u1) *
          (((b2 - a2) / 2) * ((1 : Real) / (a2 * ((1 - u1) - a2)) + (1 : Real) / (b2 * ((1 - u1) - b2))))
        = ((b2 - a2) / 2) *
            (((1 : Real) / u1) * ((1 : Real) / (a2 * ((1 - u1) - a2))) +
             ((1 : Real) / u1) * ((1 : Real) / (b2 * ((1 - u1) - b2)))) := by ring
      _ = ((b2 - a2) / 2) *
            ((1 : Real) / (u1 * a2 * (1 - u1 - a2)) + (1 : Real) / (u1 * b2 * (1 - u1 - b2))) := by
          rw [h1, h2]
  linarith

/-! ### Part 2: Unrolled-Vertex Pure-`Bool` Kernel Certificate `10823 / 10000 < k23Eta320RatCert 10 28 80` -/

/-- Direct two-endpoint unroller avoiding `List.range` allocations and bitmask divisions. -/
def sum2 (f : Nat → Nat) (a b : Nat) : Nat := f a + f b

lemma foldl_range8_eq_sum2 (g : Nat → Nat → Nat → Nat) (a1 b1 a2 b2 a3 b3 : Nat) :
    (List.range 8).foldl (fun acc m =>
      acc + g (if m % 2 = 0 then a1 else b1)
              (if (m / 2) % 2 = 0 then a2 else b2)
              (if (m / 4) % 2 = 0 then a3 else b3)) 0 =
    sum2 (fun u1 => sum2 (fun u2 => sum2 (fun u3 => g u1 u2 u3) a3 b3) a2 b2) a1 b1 := by
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr8]
  dsimp [List.foldl, sum2]
  omega

lemma foldl_range16_eq_sum2 (g : Nat → Nat → Nat → Nat → Nat)
    (a1 b1 a2 b2 a3 b3 a4 b4 : Nat) :
    (List.range 16).foldl (fun acc m =>
      acc + g (if m % 2 = 0 then a1 else b1)
              (if (m / 2) % 2 = 0 then a2 else b2)
              (if (m / 4) % 2 = 0 then a3 else b3)
              (if (m / 8) % 2 = 0 then a4 else b4)) 0 =
    sum2 (fun u1 => sum2 (fun u2 => sum2 (fun u3 => sum2 (fun u4 => g u1 u2 u3 u4) a4 b4) a3 b3) a2 b2) a1 b1 := by
  have hr16 : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide
  rw [hr16]
  dsimp [List.foldl, sum2]
  omega

def c3BoxBEta320_80 (i j : Nat) : Nat :=
  let D3 := 9600
  let I := 1440 + 22 * i
  let B1 := I + 22
  let J := 1440 + 22 * j
  let B2 := J + 22
  cond (Nat.ble i j)
    (cond (Nat.ble D3 (I + 2 * J)) 0
      (cond (and (Nat.ble (i + 1) j) (Nat.ble (B1 + 2 * B2) D3))
        (let numS := (121 * D3) * certScale
         (numS / (I * J * (D3 - I - J)) + 1) +
         (numS / (B1 * J * (D3 - B1 - J)) + 1) +
         (numS / (I * B2 * (D3 - I - B2)) + 1) +
         (numS / (B1 * B2 * (D3 - B1 - B2)) + 1))
        (let cap := 4080 - 11 * i
         let U := cond (Nat.ble B2 cap) B2 cap
         cond (Nat.ble U J) 0
           (let rem := D3 - (B1 + U)
            let V := cond (Nat.ble J rem) rem J
            cond (Nat.beq i j)
              (((D3 * (U - J) * (U - J)) * certScale) / (2 * I * J * V) + 1)
              (cond (Nat.ble (B1 + 2 * J) D3)
                (let c2 := 8160 - 22 * i - 11
                 let b22 := 2 * B2
                 let twoAvgU := cond (Nat.ble b22 c2) b22 c2
                 (((11 * D3 * (twoAvgU - 2 * J)) * certScale) / (I * J * V) + 1))
                (((22 * D3 * (U - J)) * certScale) / (I * J * V) + 1))))))
    0

def c3Eta320NatHi80 : Nat :=
  bTreeSum 7 (fun i => bTreeSum 8 (c3BoxBEta320_80 i) 0 240) 0 80

def c4BoxBEta320_28 (i j k : Nat) : Nat :=
  let D4 := 1120
  let A1 := 168 + 4 * i
  let B1 := A1 + 4
  let A2 := 168 + 4 * j
  let B2 := A2 + 4
  let A3 := 168 + 4 * k
  let B3 := A3 + 4
  cond (Nat.ble j k)
    (cond (Nat.ble D4 (A1 + A2 + 2 * A3)) 0
      (cond (and (Nat.ble (i + 1) j) (and (Nat.ble (j + 1) k) (Nat.ble (B1 + B2 + 2 * B3) D4)))
        (let numS := (8 * D4) * certScale
         sum2 (fun u1 =>
           sum2 (fun u2 =>
             sum2 (fun u3 =>
               numS / (u1 * u2 * u3 * (D4 - u1 - u2 - u3)) + 1) A3 B3) A2 B2) A1 B1)
        (let cap := 392 - 2 * (i + j)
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
                  (let cMid := 392 - 2 * (i + j) - 2
                   let uMid := cond (Nat.ble B3 cMid) B3 cMid
                   let vBox := cond (Nat.ble (B1 + B2 + 2 * A3) D4) (96 * (uMid - A3)) (96 * (U3 - A3))
                   let vSimp := (Del * Del * Del) / 2
                   let vol12 := cond (Nat.ble vBox vSimp) vBox vSimp
                   (((D4 * vol12) * certScale) / (12 * den) + 1))
                  (let cMid := 392 - 2 * (i + j) - 2
                   let uMid := cond (Nat.ble B3 cMid) B3 cMid
                   let vBox := cond (Nat.ble (B1 + B2 + 2 * A3) D4) (192 * (uMid - A3)) (192 * (U3 - A3))
                   let vSimp := Del * Del * Del
                   let vol12 := cond (Nat.ble vBox vSimp) vBox vSimp
                   (((D4 * vol12) * certScale) / (12 * den) + 1))))))))
    0

def c4RowIJEta320_28 (i j : Nat) : Nat :=
  cond (Nat.ble i j)
    (cond (Nat.ble 1120 ((168 + 4 * i) + 3 * (168 + 4 * j))) 0
      (bTreeSum 7 (c4BoxBEta320_28 i j) 0 84))
    0

def c4Eta320NatHi28 : Nat :=
  bTreeSum 5 (fun i => bTreeSum 6 (c4RowIJEta320_28 i) 0 56) 0 28

def c5BoxBEta320_10 (i1 i2 i3 i4 : Nat) : Nat :=
  let D5 := 400
  let A1 := 60 + 2 * i1
  let B1 := A1 + 2
  let A2 := 60 + 2 * i2
  let B2 := A2 + 2
  let A3 := 60 + 2 * i3
  let B3 := A3 + 2
  let A4 := 60 + 2 * i4
  let B4 := A4 + 2
  cond (Nat.ble i3 i4)
    (cond (Nat.ble D5 (A1 + A2 + A3 + 2 * A4)) 0
      (let cap := 110 - (i1 + i2 + i3)
       let U4 := cond (Nat.ble B4 cap) B4 cap
       cond (Nat.ble U4 A4) 0
         (cond (and (Nat.ble (i1 + 1) i2)
                 (and (Nat.ble (i2 + 1) i3)
                   (and (Nat.ble (i3 + 1) i4) (Nat.ble (B1 + B2 + B3 + 2 * B4) D5))))
           (let numS := D5 * certScale
            sum2 (fun u1 =>
              sum2 (fun u2 =>
                sum2 (fun u3 =>
                  sum2 (fun u4 =>
                    numS / (u1 * u2 * u3 * u4 * (D5 - u1 - u2 - u3 - u4)) + 1)
                  A4 B4) A3 B3) A2 B2) A1 B1)
           (let mu24 := c5Mu24B i1 i2 i3 i4
            let rem := D5 - (B1 + B2 + B3 + U4)
            let V5 := cond (Nat.ble A4 rem) rem A4
            (((D5 * (U4 - A4) * mu24) * certScale) / (3 * A1 * A2 * A3 * A4 * V5) + 1)))))
    0

def c5RowIJKEta320_10 (i1 i2 i3 : Nat) : Nat :=
  cond (Nat.ble i2 i3)
    (cond (Nat.ble 400 ((60 + 2 * i1) + (60 + 2 * i2) + 3 * (60 + 2 * i3))) 0
      (bTreeSum 7 (c5BoxBEta320_10 i1 i2 i3) 0 70))
    0

def c5RowIJEta320_10 (i1 i2 : Nat) : Nat :=
  cond (Nat.ble i1 i2)
    (cond (Nat.ble 400 ((60 + 2 * i1) + 4 * (60 + 2 * i2))) 0
      (bTreeSum 6 (c5RowIJKEta320_10 i1 i2) 0 50))
    0

def c5Eta320NatHi10 : Nat :=
  bTreeSum 4 (fun i1 => bTreeSum 5 (c5RowIJEta320_10 i1) 0 30) 0 10

lemma c3CellRatEta320_80_le_box (i j : Nat) (_hi : i < 80) (_hj : j < 240) :
    c3CellRatEta320 80 i j ≤ ((c3BoxBEta320_80 i j : Nat) : Rat) / (certScale : Rat) := by
  unfold c3CellRatEta320 c3BoxBEta320_80
  dsimp only []
  have h9600 : 120 * 80 = 9600 := by norm_num
  have h1440 : 18 * 80 = 1440 := by norm_num
  have h4080 : 51 * 80 = 4080 := by norm_num
  have h8160 : 102 * 80 = 8160 := by norm_num
  simp only [h9600, h1440, h4080, h8160]
  rw [cond_ble_eq_ite i j]
  by_cases hij : i ≤ j
  · have hnotlt : ¬ j < i := by omega
    rw [if_neg hnotlt, if_pos hij]
    rw [cond_ble_eq_ite 9600 ((1440 + 22 * i) + 2 * (1440 + 22 * j))]
    by_cases hg2 : (1440 + 22 * i) + 2 * (1440 + 22 * j) ≥ 9600
    · rw [if_pos hg2, if_pos hg2]; norm_num
    · rw [if_neg hg2, if_neg hg2]
      have hcond3 :
          cond (and (Nat.ble (i + 1) j) (Nat.ble ((1440 + 22 * i + 22) + 2 * (1440 + 22 * j + 22)) 9600)) =
            fun (t e : Nat) => if i < j ∧ (1440 + 22 * i + 22) + 2 * (1440 + 22 * j + 22) ≤ 9600 then t else e := by
        funext t e
        by_cases hc1 : i < j <;> by_cases hc2 : (1440 + 22 * i + 22) + 2 * (1440 + 22 * j + 22) ≤ 9600
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_true_of_le hc2]; simp [hc1, hc2]
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_false_of_not_le hc2]; simp [hc1, hc2]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [hc1]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [hc1]
      rw [congrFun (congrFun hcond3 _) _]
      by_cases hint : i < j ∧ (1440 + 22 * i + 22) + 2 * (1440 + 22 * j + 22) ≤ 9600
      · rw [if_pos hint, if_pos hint]
        let I := 1440 + 22 * i; let B1 := I + 22; let J := 1440 + 22 * j; let B2 := J + 22
        have hd1 : 0 < I * J * (9600 - I - J) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have hd2 : 0 < B1 * J * (9600 - B1 - J) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have hd3 : 0 < I * B2 * (9600 - I - B2) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have hd4 : 0 < B1 * B2 * (9600 - B1 - B2) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        exact rat_four_div_le_nat_ceil_sum (A := 121 * 9600) hd1 hd2 hd3 hd4 certScale_pos
      · rw [if_neg hint, if_neg hint, cond_ble_min]
        let I := 1440 + 22 * i; let B1 := I + 22; let J := 1440 + 22 * j; let B2 := J + 22
        rw [cond_ble_eq_ite (min B2 (4080 - 11 * i)) J]
        by_cases hg3 : min B2 (4080 - 11 * i) ≤ J
        · rw [if_pos hg3, if_pos hg3]; norm_num
        · rw [if_neg hg3, if_neg hg3, cond_ble_max, cond_beq_eq_ite i j]
          let U' := min B2 (4080 - 11 * i)
          let V' := max J (9600 - (B1 + U'))
          have hJpos : 0 < J := by omega
          have hVpos : 0 < V' := lt_of_lt_of_le hJpos (Nat.le_max_left _ _)
          have hIJV : 0 < I * J * V' := Nat.mul_pos (Nat.mul_pos (by omega) hJpos) hVpos
          by_cases heq : i = j
          · rw [if_pos heq, if_pos heq]
            have h2IJV : 0 < 2 * I * J * V' := by
              have : 2 * I * J * V' = 2 * (I * J * V') := by ring
              rw [this]; exact Nat.mul_pos (by decide) hIJV
            exact rat_div_le_nat_ceil_div h2IJV certScale_pos
          · rw [if_neg heq, if_neg heq, cond_ble_eq_ite (B1 + 2 * J) 9600]
            by_cases hmid : B1 + 2 * J ≤ 9600
            · rw [if_pos hmid, if_pos hmid, cond_ble_min]
              exact rat_div_le_nat_ceil_div hIJV certScale_pos
            · rw [if_neg hmid, if_neg hmid]
              exact rat_div_le_nat_ceil_div hIJV certScale_pos
  · have hlt : j < i := by omega
    rw [if_pos hlt, if_neg hij]; norm_num

theorem c3Eta320RatUpper_80_le_nat :
    c3Eta320RatUpper 80 ≤ ((c3Eta320NatHi80 : Nat) : Rat) / (certScale : Rat) := by
  have hfoldEq :
      c3Eta320NatHi80 =
        (List.range 80).foldl (fun acc1 i =>
          (List.range 240).foldl (fun acc2 j => acc2 + c3BoxBEta320_80 i j) acc1) 0 := by
    unfold c3Eta320NatHi80
    rw [bTreeSum_zero_eq_foldl]
    apply foldl_congr_mem
    intro i _ acc1
    rw [bTreeSum_zero_eq_foldl, ← foldl_add_shift]
  rw [hfoldEq]
  unfold c3Eta320RatUpper
  apply foldl_le_nat_scale_gen (S := certScale) (List.range 80)
  · intro i hi acc1R acc1N hacc1
    apply foldl_le_nat_scale_gen (S := certScale) (List.range 240)
    · intro j hj acc2R acc2N hacc2
      have hcell := c3CellRatEta320_80_le_box i j (List.mem_range.mp hi) (List.mem_range.mp hj)
      have hadd :
          (((acc2N + c3BoxBEta320_80 i j : Nat) : Rat)) / (certScale : Rat) =
            ((acc2N : Nat) : Rat) / (certScale : Rat) +
              ((c3BoxBEta320_80 i j : Nat) : Rat) / (certScale : Rat) := by
        push_cast; exact add_div _ _ _
      linarith
    · exact hacc1
  · norm_num

lemma c4CellRatEta320_28_le_box (i j k : Nat) (_hi : i < 28) (_hj : j < 56) (_hk : k < 84) :
    c4CellRatEta320 28 i j k ≤ ((c4BoxBEta320_28 i j k : Nat) : Rat) / (certScale : Rat) := by
  unfold c4CellRatEta320 c4BoxBEta320_28
  dsimp only []
  have h1120 : 40 * 28 = 1120 := by norm_num
  have h168 : 6 * 28 = 168 := by norm_num
  have h392 : 14 * 28 = 392 := by norm_num
  simp only [h1120, h168, h392]
  rw [cond_ble_eq_ite j k]
  by_cases hjk : j ≤ k
  · have hnotlt : ¬ k < j := by omega
    rw [if_neg hnotlt, if_pos hjk]
    let A1 := 168 + 4 * i; let B1 := A1 + 4
    let A2 := 168 + 4 * j; let B2 := A2 + 4
    let A3 := 168 + 4 * k; let B3 := A3 + 4
    rw [cond_ble_eq_ite 1120 (A1 + A2 + 2 * A3)]
    by_cases hg4 : A1 + A2 + 2 * A3 ≥ 1120
    · rw [if_pos hg4, if_pos hg4]; norm_num
    · rw [if_neg hg4, if_neg hg4]
      have hcondInt :
          cond (and (Nat.ble (i + 1) j) (and (Nat.ble (j + 1) k) (Nat.ble (B1 + B2 + 2 * B3) 1120))) =
            fun (t e : Nat) => if i < j ∧ j < k ∧ B1 + B2 + 2 * B3 ≤ 1120 then t else e := by
        funext t e
        by_cases c1 : i < j <;> by_cases c2 : j < k <;> by_cases c3 : B1 + B2 + 2 * B3 ≤ 1120
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_true_of_le (by omega : j + 1 ≤ k), ble_true_of_le c3]; simp [c1, c2, c3]
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_true_of_le (by omega : j + 1 ≤ k), ble_false_of_not_le c3]; simp [c1, c2, c3]
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_false_of_not_le (by omega : ¬ (j + 1 ≤ k))]; simp [c1, c2]
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_false_of_not_le (by omega : ¬ (j + 1 ≤ k))]; simp [c1, c2]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [c1]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [c1]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [c1]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [c1]
      rw [congrFun (congrFun hcondInt _) _]
      by_cases hint : i < j ∧ j < k ∧ B1 + B2 + 2 * B3 ≤ 1120
      · rw [if_pos hint, if_pos hint]
        rw [← foldl_range8_eq_sum2 (fun u1 u2 u3 => ((8 * 1120) * certScale) / (u1 * u2 * u3 * (1120 - u1 - u2 - u3)) + 1) A1 B1 A2 B2 A3 B3]
        apply foldl_vertex_le_nat_scale 8 (8 * 1120)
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
              (if (m / 4) % 2 = 0 then A3 else B3) < 1120 := by
          calc (if m % 2 = 0 then A1 else B1) + (if (m / 2) % 2 = 0 then A2 else B2) +
                (if (m / 4) % 2 = 0 then A3 else B3)
              ≤ B1 + B2 + B3 := Nat.add_le_add (Nat.add_le_add hu1 hu2) hu3
            _ < 1120 := by dsimp [B1, B2, B3, A1, A2, A3] at hint ⊢; omega
        have hpos4 : 0 < 1120 - (if m % 2 = 0 then A1 else B1) - (if (m / 2) % 2 = 0 then A2 else B2) -
            (if (m / 4) % 2 = 0 then A3 else B3) := by
          rw [Nat.sub_sub, Nat.sub_sub]
          simp only [← Nat.add_assoc]
          exact Nat.sub_pos_of_lt hsum_lt
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hpos1 hpos2) hpos3) hpos4
      · rw [if_neg hint, if_neg hint, cond_ble_min]
        let U3 := min B3 (392 - 2 * (i + j))
        rw [cond_ble_eq_ite U3 A3]
        by_cases hg5 : U3 ≤ A3
        · rw [if_pos hg5, if_pos hg5]; norm_num
        · rw [if_neg hg5, if_neg hg5, cond_ble_max]
          let V4 := max A3 (1120 - (B1 + B2 + U3))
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

theorem c4Eta320RatUpper_28_le_nat :
    c4Eta320RatUpper 28 ≤ ((c4Eta320NatHi28 : Nat) : Rat) / (certScale : Rat) := by
  have hfoldEq :
      c4Eta320NatHi28 =
        (List.range 28).foldl (fun acc1 i =>
          (List.range 56).foldl (fun acc2 j =>
            if j < i then acc2
            else if (168 + 4 * i) + 3 * (168 + 4 * j) ≥ 1120 then acc2
            else (List.range 84).foldl (fun acc3 k => acc3 + c4BoxBEta320_28 i j k) acc2
          ) acc1) 0 := by
    unfold c4Eta320NatHi28
    rw [bTreeSum_zero_eq_foldl]
    apply foldl_congr_mem
    intro i _ acc1
    rw [bTreeSum_zero_eq_foldl, ← foldl_add_shift]
    apply foldl_congr_mem
    intro j _ acc2
    unfold c4RowIJEta320_28
    rw [cond_ble_eq_ite i j]
    by_cases hij : i ≤ j
    · have hnotlt : ¬ j < i := by omega
      rw [if_pos hij, if_neg hnotlt, cond_ble_eq_ite 1120 ((168 + 4 * i) + 3 * (168 + 4 * j))]
      by_cases hg2 : (168 + 4 * i) + 3 * (168 + 4 * j) ≥ 1120
      · rw [if_pos hg2, if_pos hg2, Nat.add_zero]
      · rw [if_neg hg2, if_neg hg2, bTreeSum_zero_eq_foldl, ← foldl_add_shift]
    · have hlt : j < i := by omega
      rw [if_neg hij, if_pos hlt, Nat.add_zero]
  rw [hfoldEq]
  unfold c4Eta320RatUpper
  apply foldl_le_nat_scale_gen (S := certScale) (List.range 28)
  · intro i hi acc1R acc1N hacc1
    apply foldl_le_nat_scale_gen (S := certScale) (List.range 56)
    · intro j hj acc2R acc2N hacc2
      by_cases hjlt : j < i
      · rw [if_pos hjlt, if_pos hjlt]; exact hacc2
      · rw [if_neg hjlt, if_neg hjlt]
        have h1120 : 40 * 28 = 1120 := by norm_num
        have h168 : 6 * 28 = 168 := by norm_num
        simp only [h1120, h168]
        by_cases hg2 : (168 + 4 * i) + 3 * (168 + 4 * j) ≥ 1120
        · rw [if_pos hg2, if_pos hg2]; exact hacc2
        · rw [if_neg hg2, if_neg hg2]
          apply foldl_le_nat_scale_gen (S := certScale) (List.range 84)
          · intro k hk acc3R acc3N hacc3
            have hcell := c4CellRatEta320_28_le_box i j k
              (List.mem_range.mp hi) (List.mem_range.mp hj) (List.mem_range.mp hk)
            have hadd :
                (((acc3N + c4BoxBEta320_28 i j k : Nat) : Rat)) / (certScale : Rat) =
                  ((acc3N : Nat) : Rat) / (certScale : Rat) +
                    ((c4BoxBEta320_28 i j k : Nat) : Rat) / (certScale : Rat) := by
              push_cast; exact add_div _ _ _
            linarith
          · exact hacc2
    · exact hacc1
  · norm_num

lemma c5CellRatEta320_10_le_box (i1 i2 i3 i4 : Nat)
    (_h1 : i1 < 10) (_h2 : i2 < 30) (_h3 : i3 < 50) (_h4 : i4 < 70) :
    c5CellRatEta320 10 i1 i2 i3 i4 ≤
      ((c5BoxBEta320_10 i1 i2 i3 i4 : Nat) : Rat) / (certScale : Rat) := by
  unfold c5CellRatEta320 c5BoxBEta320_10
  dsimp only []
  have h400 : 40 * 10 = 400 := by norm_num
  have h60 : 6 * 10 = 60 := by norm_num
  have h110 : 11 * 10 = 110 := by norm_num
  simp only [h400, h60, h110]
  rw [cond_ble_eq_ite i3 i4]
  by_cases h34 : i3 ≤ i4
  · have hnotlt : ¬ i4 < i3 := by omega
    rw [if_neg hnotlt, if_pos h34]
    let A1 := 60 + 2 * i1; let B1 := A1 + 2
    let A2 := 60 + 2 * i2; let B2 := A2 + 2
    let A3 := 60 + 2 * i3; let B3 := A3 + 2
    let A4 := 60 + 2 * i4; let B4 := A4 + 2
    rw [cond_ble_eq_ite 400 (A1 + A2 + A3 + 2 * A4)]
    by_cases hg5 : A1 + A2 + A3 + 2 * A4 ≥ 400
    · rw [if_pos hg5, if_pos hg5]; norm_num
    · rw [if_neg hg5, if_neg hg5, cond_ble_min]
      let U4 := min B4 (110 - (i1 + i2 + i3))
      rw [cond_ble_eq_ite U4 A4]
      by_cases hg6 : U4 ≤ A4
      · rw [if_pos hg6, if_pos hg6]; norm_num
      · rw [if_neg hg6, if_neg hg6]
        have hcondInt :
            cond (and (Nat.ble (i1 + 1) i2)
              (and (Nat.ble (i2 + 1) i3)
                (and (Nat.ble (i3 + 1) i4) (Nat.ble (B1 + B2 + B3 + 2 * B4) 400)))) =
              fun (t e : Nat) =>
                if i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ B1 + B2 + B3 + 2 * B4 ≤ 400 then t else e := by
          funext t e
          by_cases c1 : i1 < i2
          · rw [ble_true_of_le (by omega : i1 + 1 ≤ i2)]
            by_cases c2 : i2 < i3
            · rw [ble_true_of_le (by omega : i2 + 1 ≤ i3)]
              by_cases c3 : i3 < i4 <;> by_cases c4 : B1 + B2 + B3 + 2 * B4 ≤ 400
              · rw [ble_true_of_le (by omega : i3 + 1 ≤ i4), ble_true_of_le c4]; simp [c1, c2, c3, c4]
              · rw [ble_true_of_le (by omega : i3 + 1 ≤ i4), ble_false_of_not_le c4]; simp [c1, c2, c3, c4]
              · rw [ble_false_of_not_le (by omega : ¬ (i3 + 1 ≤ i4))]; simp [c1, c2, c3]
              · rw [ble_false_of_not_le (by omega : ¬ (i3 + 1 ≤ i4))]; simp [c1, c2, c3]
            · rw [ble_false_of_not_le (by omega : ¬ (i2 + 1 ≤ i3))]; simp [c1, c2]
          · rw [ble_false_of_not_le (by omega : ¬ (i1 + 1 ≤ i2))]; simp [c1]
        rw [congrFun (congrFun hcondInt _) _]
        by_cases hint : i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ B1 + B2 + B3 + 2 * B4 ≤ 400
        · rw [if_pos hint, if_pos hint]
          rw [← foldl_range16_eq_sum2 (fun u1 u2 u3 u4 => (400 * certScale) / (u1 * u2 * u3 * u4 * (400 - u1 - u2 - u3 - u4)) + 1) A1 B1 A2 B2 A3 B3 A4 B4]
          apply foldl_vertex_le_nat_scale 16 400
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
                (if (m / 4) % 2 = 0 then A3 else B3) + (if (m / 8) % 2 = 0 then A4 else B4) < 400 := by
            calc (if m % 2 = 0 then A1 else B1) + (if (m / 2) % 2 = 0 then A2 else B2) +
                  (if (m / 4) % 2 = 0 then A3 else B3) + (if (m / 8) % 2 = 0 then A4 else B4)
                ≤ B1 + B2 + B3 + B4 :=
                  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu1 hu2) hu3) hu4
              _ < 400 := by dsimp [B1, B2, B3, B4, A1, A2, A3, A4] at hint ⊢; omega
          have hp5 : 0 < 400 - (if m % 2 = 0 then A1 else B1) - (if (m / 2) % 2 = 0 then A2 else B2) -
              (if (m / 4) % 2 = 0 then A3 else B3) - (if (m / 8) % 2 = 0 then A4 else B4) := by
            rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
            simp only [← Nat.add_assoc]
            exact Nat.sub_pos_of_lt hsum_lt
          exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1 hp2) hp3) hp4) hp5
        · rw [if_neg hint, if_neg hint, cond_ble_max, c5Mu24B_eq_ite]
          let V5 := max A4 (400 - (B1 + B2 + B3 + U4))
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

theorem c5Eta320RatUpper_10_le_nat :
    c5Eta320RatUpper 10 ≤ ((c5Eta320NatHi10 : Nat) : Rat) / (certScale : Rat) := by
  have hfoldEq :
      c5Eta320NatHi10 =
        (List.range 10).foldl (fun acc1 i1 =>
          (List.range 30).foldl (fun acc2 i2 =>
            if i2 < i1 then acc2
            else if (60 + 2 * i1) + 4 * (60 + 2 * i2) ≥ 400 then acc2
            else (List.range 50).foldl (fun acc3 i3 =>
              if i3 < i2 then acc3
              else if (60 + 2 * i1) + (60 + 2 * i2) + 3 * (60 + 2 * i3) ≥ 400 then acc3
              else (List.range 70).foldl (fun acc4 i4 => acc4 + c5BoxBEta320_10 i1 i2 i3 i4) acc3
            ) acc2
          ) acc1) 0 := by
    unfold c5Eta320NatHi10
    rw [bTreeSum_zero_eq_foldl]
    apply foldl_congr_mem
    intro i1 _ acc1
    rw [bTreeSum_zero_eq_foldl, ← foldl_add_shift]
    apply foldl_congr_mem
    intro i2 _ acc2
    unfold c5RowIJEta320_10
    rw [cond_ble_eq_ite i1 i2]
    by_cases h12 : i1 ≤ i2
    · have hnot12 : ¬ i2 < i1 := by omega
      rw [if_pos h12, if_neg hnot12, cond_ble_eq_ite 400 ((60 + 2 * i1) + 4 * (60 + 2 * i2))]
      by_cases hg2 : (60 + 2 * i1) + 4 * (60 + 2 * i2) ≥ 400
      · rw [if_pos hg2, if_pos hg2, Nat.add_zero]
      · rw [if_neg hg2, if_neg hg2, bTreeSum_zero_eq_foldl, ← foldl_add_shift]
        apply foldl_congr_mem
        intro i3 _ acc3
        unfold c5RowIJKEta320_10
        rw [cond_ble_eq_ite i2 i3]
        by_cases h23 : i2 ≤ i3
        · have hnot23 : ¬ i3 < i2 := by omega
          rw [if_pos h23, if_neg hnot23,
              cond_ble_eq_ite 400 ((60 + 2 * i1) + (60 + 2 * i2) + 3 * (60 + 2 * i3))]
          by_cases hg3 : (60 + 2 * i1) + (60 + 2 * i2) + 3 * (60 + 2 * i3) ≥ 400
          · rw [if_pos hg3, if_pos hg3, Nat.add_zero]
          · rw [if_neg hg3, if_neg hg3, bTreeSum_zero_eq_foldl, ← foldl_add_shift]
        · have hlt23 : i3 < i2 := by omega
          rw [if_neg h23, if_pos hlt23, Nat.add_zero]
    · have hlt12 : i2 < i1 := by omega
      rw [if_neg h12, if_pos hlt12, Nat.add_zero]
  rw [hfoldEq]
  unfold c5Eta320RatUpper
  dsimp only []
  have h400 : 40 * 10 = 400 := by norm_num
  have h60 : 6 * 10 = 60 := by norm_num
  simp only [h400, h60]
  apply foldl_le_nat_scale_gen (S := certScale) (List.range 10)
  · intro i1 hi1 acc1R acc1N hacc1
    apply foldl_le_nat_scale_gen (S := certScale) (List.range 30)
    · intro i2 hi2 acc2R acc2N hacc2
      by_cases h12 : i2 < i1
      · rw [if_pos h12, if_pos h12]; exact hacc2
      · rw [if_neg h12, if_neg h12]
        by_cases hg2 : (60 + 2 * i1) + 4 * (60 + 2 * i2) ≥ 400
        · rw [if_pos hg2, if_pos hg2]; exact hacc2
        · rw [if_neg hg2, if_neg hg2]
          apply foldl_le_nat_scale_gen (S := certScale) (List.range 50)
          · intro i3 hi3 acc3R acc3N hacc3
            by_cases h23 : i3 < i2
            · rw [if_pos h23, if_pos h23]; exact hacc3
            · rw [if_neg h23, if_neg h23]
              by_cases hg3 : (60 + 2 * i1) + (60 + 2 * i2) + 3 * (60 + 2 * i3) ≥ 400
              · rw [if_pos hg3, if_pos hg3]; exact hacc3
              · rw [if_neg hg3, if_neg hg3]
                apply foldl_le_nat_scale_gen (S := certScale) (List.range 70)
                · intro i4 hi4 acc4R acc4N hacc4
                  have hcell := c5CellRatEta320_10_le_box i1 i2 i3 i4
                    (List.mem_range.mp hi1) (List.mem_range.mp hi2)
                    (List.mem_range.mp hi3) (List.mem_range.mp hi4)
                  have hadd :
                      (((acc4N + c5BoxBEta320_10 i1 i2 i3 i4 : Nat) : Rat)) / (certScale : Rat) =
                        ((acc4N : Nat) : Rat) / (certScale : Rat) +
                          ((c5BoxBEta320_10 i1 i2 i3 i4 : Nat) : Rat) / (certScale : Rat) := by
                    push_cast; exact add_div _ _ _
                  linarith
                · exact hacc3
          · exact hacc2
    · exact hacc1
  · norm_num

set_option maxHeartbeats 16000000 in
theorem nat_cert_margin_10823_eta320 :
    4 * (c4Eta320NatHi28 + c5Eta320NatHi10 + c6Eta320NatHi) < 4 * log73NatLo ∧
    0 < c2Eta320NatHi + c3Eta320NatHi80 ∧
    10823 * (c2Eta320NatHi + c3Eta320NatHi80) <
      10000 * (4 * log73NatLo - 4 * (c4Eta320NatHi28 + c5Eta320NatHi10 + c6Eta320NatHi)) := by
  decide

/-- Higher-Resolution (`(10, 28, 80)`, `19,217` boxes) Pure-Kernel Rational Certificate at `η = 3/20`:
    `(10823 / 10000 : Rat) < k23Eta320RatCert 10 28 80` (`+8.23%` spare margin, zero `native_decide`). -/
theorem ten_thousand_823_lt_k23Eta320RatCert_10_28_80 :
    (10823 / 10000 : Rat) < k23Eta320RatCert 10 28 80 := by
  unfold k23Eta320RatCert
  obtain ⟨hnum_lt, _, hmargin⟩ := nat_cert_margin_10823_eta320
  have hlog := log73RatLo_ge_nat
  have hc2 := c2Eta320RatUpper_le_nat
  have hc3 := c3Eta320RatUpper_80_le_nat
  have hc4 := c4Eta320RatUpper_28_le_nat
  have hc5 := c5Eta320RatUpper_10_le_nat
  have hc6 := c6Eta320RatUpper_le_nat
  have hden_pos : (0 : Rat) < c2Eta320RatUpper + c3Eta320RatUpper 80 :=
    add_pos_of_pos_of_nonneg c2Eta320RatUpper_pos (c3Eta320RatUpper_nonneg 80)
  have hnum_ge :
      (((4 * log73NatLo - 4 * (c4Eta320NatHi28 + c5Eta320NatHi10 + c6Eta320NatHi) : Nat) : Rat)) /
          (certScale : Rat) ≤
        4 * log73RatLo - 4 * (c4Eta320RatUpper 28 + c5Eta320RatUpper 10 + c6Eta320RatUpper) := by
    rw [Nat.cast_sub (le_of_lt hnum_lt)]
    have hsplit :
        (((4 * log73NatLo : Nat) : Rat) -
          ((4 * (c4Eta320NatHi28 + c5Eta320NatHi10 + c6Eta320NatHi) : Nat) : Rat)) / (certScale : Rat) =
          4 * (((log73NatLo : Nat) : Rat) / (certScale : Rat)) -
            4 * (((c4Eta320NatHi28 : Nat) : Rat) / (certScale : Rat) +
                 ((c5Eta320NatHi10 : Nat) : Rat) / (certScale : Rat) +
                 ((c6Eta320NatHi : Nat) : Rat) / (certScale : Rat)) := by
      push_cast; ring
    rw [hsplit]
    linarith
  have hden_le :
      c2Eta320RatUpper + c3Eta320RatUpper 80 ≤
        (((c2Eta320NatHi + c3Eta320NatHi80 : Nat) : Rat)) / (certScale : Rat) := by
    have hsplit :
        (((c2Eta320NatHi + c3Eta320NatHi80 : Nat) : Rat)) / (certScale : Rat) =
          ((c2Eta320NatHi : Nat) : Rat) / (certScale : Rat) +
            ((c3Eta320NatHi80 : Nat) : Rat) / (certScale : Rat) := by
      push_cast; exact add_div _ _ _
    linarith
  have hmarginQ :
      (10823 : Rat) * (((c2Eta320NatHi + c3Eta320NatHi80 : Nat) : Rat)) <
        (10000 : Rat) *
          (((4 * log73NatLo - 4 * (c4Eta320NatHi28 + c5Eta320NatHi10 + c6Eta320NatHi) : Nat) : Rat)) := by
    exact_mod_cast hmargin
  have hS_pos : (0 : Rat) < (certScale : Rat) := certScale_rat_pos
  have hmargin_scaled :
      (10823 : Rat) * (c2Eta320RatUpper + c3Eta320RatUpper 80) <
        (10000 : Rat) *
          (4 * log73RatLo - 4 * (c4Eta320RatUpper 28 + c5Eta320RatUpper 10 + c6Eta320RatUpper)) := by
    have h1 : (10823 : Rat) * (c2Eta320RatUpper + c3Eta320RatUpper 80) ≤
        (10823 : Rat) * ((((c2Eta320NatHi + c3Eta320NatHi80 : Nat) : Rat)) / (certScale : Rat)) := by
      linarith
    have hdiv :
        (10823 : Rat) * (((c2Eta320NatHi + c3Eta320NatHi80 : Nat) : Rat)) / (certScale : Rat) <
          (10000 : Rat) *
            (((4 * log73NatLo - 4 * (c4Eta320NatHi28 + c5Eta320NatHi10 + c6Eta320NatHi) : Nat) : Rat)) /
            (certScale : Rat) :=
      div_lt_div_of_pos_right hmarginQ hS_pos
    have eqL :
        (10823 : Rat) * ((((c2Eta320NatHi + c3Eta320NatHi80 : Nat) : Rat)) / (certScale : Rat)) =
          (10823 : Rat) * (((c2Eta320NatHi + c3Eta320NatHi80 : Nat) : Rat)) / (certScale : Rat) := by
      ring
    have eqR :
        (10000 : Rat) *
          ((((4 * log73NatLo - 4 * (c4Eta320NatHi28 + c5Eta320NatHi10 + c6Eta320NatHi) : Nat) : Rat)) /
            (certScale : Rat)) =
          (10000 : Rat) *
            (((4 * log73NatLo - 4 * (c4Eta320NatHi28 + c5Eta320NatHi10 + c6Eta320NatHi) : Nat) : Rat)) /
            (certScale : Rat) := by
      ring
    linarith
  rw [div_lt_div_iff₀ (by norm_num : (0 : Rat) < 10000) hden_pos]
  linarith

/-! ### Part 3: Unbroken `[2, V]` Super-Zero-Cone & Bilateral Cross-Pollution Equalization -/

/-- No product of two distinct primes is a prime power. -/
lemma not_isPrimePow_of_prime_mul_prime {p1 p2 : Nat}
    (hp1 : Nat.Prime p1) (hp2 : Nat.Prime p2) (h12 : p1 < p2) :
    ¬ IsPrimePow (p1 * p2) := by
  intro hpp
  obtain ⟨p, k, hp, _, hpk⟩ := (isPrimePow_nat_iff (p1 * p2)).mp hpp
  have hp_prime : Nat.Prime p := hp
  have hd1 : p1 ∣ p ^ k := ⟨p2, by linarith⟩
  have hd2 : p2 ∣ p ^ k := ⟨p1, by linarith⟩
  have heq1 : p1 = p := (Nat.dvd_prime hp_prime).mp (hp1.dvd_of_dvd_pow hd1) |>.resolve_left hp1.ne_one
  have heq2 : p2 = p := (Nat.dvd_prime hp_prime).mp (hp2.dvd_of_dvd_pow hd2) |>.resolve_left hp2.ne_one
  omega

/-- Sub-`U0` skew triprime evaluation: when `p1 < p2`, `p1 * p2 ≤ U0 < q` (`p1, p2, q` prime),
    the divisors of `p1 * p2 * q` bounded by `U0` are `{1, p1, p2, p1 * p2}`. -/
theorem boundedSqPresieve_sub_U0_triprime
    {U0 p1 p2 q : Nat} {rho : Nat → Real}
    (hp1 : Nat.Prime p1) (hp2 : Nat.Prime p2) (hq : Nat.Prime q)
    (h12 : p1 < p2) (hprod : p1 * p2 ≤ U0) (hqU : U0 < q) :
    boundedSqPresieve U0 rho (p1 * p2 * q) =
      (rho 1 + rho p1 + rho p2 + rho (p1 * p2)) ^ 2 := by
  unfold boundedSqPresieve
  have hp1_gt1 : 1 < p1 := hp1.one_lt
  have hp2_gt1 : 1 < p2 := hp2.one_lt
  have hp1_lt_prod : p1 < p1 * p2 := by nlinarith
  have hp2_lt_prod : p2 < p1 * p2 := by nlinarith
  have hp1U : p1 ≤ U0 := le_trans (le_of_lt hp1_lt_prod) hprod
  have hp2U : p2 ≤ U0 := le_trans (le_of_lt hp2_lt_prod) hprod
  have h1U : 1 ≤ U0 := le_trans (le_of_lt hp1_gt1) hp1U
  have hnz : p1 * p2 * q ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero hp1.ne_zero hp2.ne_zero) hq.ne_zero
  have hfilt : (p1 * p2 * q).divisors.filter (fun u => u ≤ U0) = {1, p1, p2, p1 * p2} := by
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
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem12
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨one_dvd _, h1U⟩
      · exact ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) q, hp1U⟩
      · exact ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) q, hp2U⟩
      · exact ⟨dvd_mul_right _ _, hprod⟩
  have hm1 : (1 : Nat) ∉ ({p1, p2, p1 * p2} : Finset Nat) := by simp; omega
  have hmp1 : p1 ∉ ({p2, p1 * p2} : Finset Nat) := by simp; omega
  have hmp2 : p2 ∉ ({p1 * p2} : Finset Nat) := by simp; omega
  rw [hfilt, Finset.sum_insert hm1, Finset.sum_insert hmp1, Finset.sum_insert hmp2,
      Finset.sum_singleton]
  ring

/-- Affine linear Selberg pre-sieve (`P_1(t) = 1 - t`, `rho(u) = μ(u) * (1 - L(u))`) vanishes
    identically on every sub-`U0` skew triprime `p1 * p2 * q` (`p1 * p2 ≤ U0 < q`). -/
theorem affine_presieve_sub_U0_triprime_zero
    {U0 p1 p2 q : Nat} {L : Nat → Real}
    (hp1 : Nat.Prime p1) (hp2 : Nat.Prime p2) (hq : Nat.Prime q)
    (h12 : p1 < p2) (hprod : p1 * p2 ≤ U0) (hqU : U0 < q)
    (hL1 : L 1 = 0) (hLmul : L (p1 * p2) = L p1 + L p2) :
    boundedSqPresieve U0 (fun u => (moebius u : Real) * (1 - L u)) (p1 * p2 * q) = 0 := by
  rw [boundedSqPresieve_sub_U0_triprime hp1 hp2 hq h12 hprod hqU]
  have hm1 : moebius 1 = 1 := ArithmeticFunction.moebius_apply_one
  have hmp1 : moebius p1 = -1 := ArithmeticFunction.moebius_apply_prime hp1
  have hmp2 : moebius p2 = -1 := ArithmeticFunction.moebius_apply_prime hp2
  have hm12 : moebius (p1 * p2) = 1 := by
    rw [moebius_mul_prime_of_dvd_lt hp1.pos (dvd_refl p1) hp2 h12, hmp1]; ring
  rw [hm1, hmp1, hmp2, hm12, hL1, hLmul]
  push_cast
  ring

/-- Unbroken `[2, V]` Triprime Super-Zero-Cone Theorem (`Paper 7` Theorem 1.4(vii)):
    Under aligned roughness `U = U0` and affine linear Selberg pre-sieve `P_1(t) = 1 - t`,
    sub-`U0` forward-difference pre-sieve annihilation (`p1 * p2 ≤ U0`) and roughness-free
    skew zero-cone vanishing (`U0 < p1 * p2 ≤ V`) merge seamlessly so that
      `W_{P_1}^+(p1 * p2 * q) * K_UV U0 V Y (p1 * p2 * q) = 0`
    holds unconditionally for EVERY pair of primes `p1 < p2` with `p1 * p2 ≤ V` and prime `q > Y`. -/
theorem unbroken_triprime_super_zero_cone_P1
    {U0 V Y p1 p2 q : Nat} {L : Nat → Real}
    (hU0 : 1 ≤ U0) (hU0V : U0 ≤ V) (hVY : V < Y)
    (hp1 : Nat.Prime p1) (hp2 : Nat.Prime p2) (hq : Nat.Prime q)
    (h12 : p1 < p2) (hprodV : p1 * p2 ≤ V) (hYq : Y < q)
    (hL1 : L 1 = 0) (hLmul : L (p1 * p2) = L p1 + L p2) :
    boundedSqPresieve U0 (fun u => (moebius u : Real) * (1 - L u)) (p1 * p2 * q) *
      K_UV U0 V Y (p1 * p2 * q) = 0 := by
  by_cases hle : p1 * p2 ≤ U0
  · have hqU : U0 < q := by omega
    rw [affine_presieve_sub_U0_triprime_zero hp1 hp2 hq h12 hle hqU hL1 hLmul, zero_mul]
  · have hgt : U0 < p1 * p2 := by omega
    have hnotpp : ¬ IsPrimePow (p1 * p2) := not_isPrimePow_of_prime_mul_prime hp1 hp2 h12
    rw [K_UV_roughness_free_zero_cone hU0 hgt hnotpp hprodV hVY hq hYq, mul_zero]

/-- Degree-2 (`P_2(t) = 1 - t^2`) third mixed forward-difference annihilation identity (`k = 3`). -/
theorem quadratic_third_diff_zero (t1 t2 t3 : Real) :
    (1 : Real) - (1 - t1 ^ 2) - (1 - t2 ^ 2) - (1 - t3 ^ 2) +
      (1 - (t1 + t2) ^ 2) + (1 - (t1 + t3) ^ 2) + (1 - (t2 + t3) ^ 2) -
      (1 - (t1 + t2 + t3) ^ 2) = 0 := by
  ring

/-- Bilateral Semiprime Skew Cross-Pollution Convexity & Degree Equalization (`Paper 7` Theorem 1.4(vii)):
    For any positive degrees `nL, nR > 0`, `I_skew(P_{nL}) + I_skew(P_{nR}) = 1/(2*nL) + 1/(2*nR)`
    exceeds the equal-degree value `2 / (nL + nR)` by `(nL - nR)^2 / (2 * nL * nR * (nL + nR)) ≥ 0`. -/
theorem bilateral_skew_cross_pollution_degree_equalization {nL nR : Real}
    (hL : 0 < nL) (hR : 0 < nR) :
    (1 : Real) / (2 * nL) + (1 : Real) / (2 * nR) - (2 : Real) / (nL + nR) =
      (nL - nR) ^ 2 / (2 * nL * nR * (nL + nR)) ∧
    (2 : Real) / (nL + nR) ≤ (1 : Real) / (2 * nL) + (1 : Real) / (2 * nR) := by
  have hsum : 0 < nL + nR := add_pos hL hR
  have hid :
      (1 : Real) / (2 * nL) + (1 : Real) / (2 * nR) - (2 : Real) / (nL + nR) =
        (nL - nR) ^ 2 / (2 * nL * nR * (nL + nR)) := by
    field_simp [ne_of_gt hL, ne_of_gt hR, ne_of_gt hsum]
    ring
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ (nL - nR) ^ 2 / (2 * nL * nR * (nL + nR)) := by positivity
  linarith

/-! ### Part 4: Sparse Farey Window Cardinality Cap & Sharp Mod-`q` DFT Bilinear Cone Bound -/

/-- Telescoping sum over `Fin J`: `∑ i : Fin J, (θ i.succ - θ i.castSucc) = θ (Fin.last J) - θ 0`. -/
lemma fin_sum_sub_telescope : ∀ (J : Nat) (θ : Fin (J + 1) → Real),
    (∑ i : Fin J, (θ i.succ - θ i.castSucc)) = θ (Fin.last J) - θ 0
  | 0, θ => by simp
  | J + 1, θ => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_sub_telescope J (fun i => θ i.castSucc)
    have hcomm : ∀ i : Fin J, i.castSucc.succ = i.succ.castSucc := fun i => Fin.ext (by simp)
    simp only [hcomm] at ih ⊢
    rw [ih]
    have h0 : (0 : Fin (J + 1)).castSucc = (0 : Fin (J + 2)) := rfl
    have hlast : (Fin.last J).succ = Fin.last (J + 1) := rfl
    rw [h0, hlast]
    ring

/-- Sparse Farey Window Cardinality Cap (`Paper 7` Theorem 1.5(i)):
    If `J + 1` sorted reduced fractions `θ_0 < ... < θ_J` in `[γ - 1/(2H), γ + 1/(2H)]` have
    denominators `≤ 2R` (so adjacent spacing is `≥ 1 / (4 * R^2)`), then `(J : Real) ≤ (4 * R^2) / H`. -/
theorem sparse_farey_window_card_bound
    {J : Nat} {R H : Real} (θ : Fin (J + 1) → Real)
    (hR : 0 < R) (hH : 0 < H)
    (hgap : ∀ i : Fin J, (1 : Real) / (4 * R ^ 2) ≤ θ i.succ - θ i.castSucc)
    (hwidth : θ (Fin.last J) - θ 0 ≤ (1 : Real) / H) :
    (J : Real) ≤ (4 * R ^ 2) / H := by
  have hsum_ge :
      (J : Real) * ((1 : Real) / (4 * R ^ 2)) ≤ ∑ i : Fin J, (θ i.succ - θ i.castSucc) := by
    have hconst :
        (∑ _i : Fin J, (1 : Real) / (4 * R ^ 2)) = (J : Real) * ((1 : Real) / (4 * R ^ 2)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hconst]
    exact Finset.sum_le_sum (fun i _ => hgap i)
  rw [fin_sum_sub_telescope] at hsum_ge
  have hle : (J : Real) / (4 * R ^ 2) ≤ (1 : Real) / H := by
    have : (J : Real) * ((1 : Real) / (4 * R ^ 2)) = (J : Real) / (4 * R ^ 2) := by ring
    linarith
  have h4R2 : 0 < 4 * R ^ 2 := by positivity
  rw [div_le_div_iff₀ h4R2 hH] at hle
  rw [le_div_iff₀ hH]
  linarith

/-- Complex Cauchy-Schwarz over a finite index set `Fin q` in real/imaginary coordinates:
    `(∑_c α_c U_c)^2 + (∑_c α_c V_c)^2 ≤ (∑_c α_c^2) * (∑_c (U_c^2 + V_c^2))`. -/
lemma real_complex_fin_cauchy_schwarz {q : Nat} (α U V : Fin q → Real) :
    (∑ c : Fin q, α c * U c) ^ 2 + (∑ c : Fin q, α c * V c) ^ 2 ≤
      (∑ c : Fin q, (α c) ^ 2) * (∑ c : Fin q, ((U c) ^ 2 + (V c) ^ 2)) := by
  have hcsU : (∑ c : Fin q, α c * U c) ^ 2 ≤ (∑ c : Fin q, (α c) ^ 2) * (∑ c : Fin q, (U c) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α U
  have hcsV : (∑ c : Fin q, α c * V c) ^ 2 ≤ (∑ c : Fin q, (α c) ^ 2) * (∑ c : Fin q, (V c) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α V
  have hsplit :
      (∑ c : Fin q, (α c) ^ 2) * (∑ c : Fin q, ((U c) ^ 2 + (V c) ^ 2)) =
        (∑ c : Fin q, (α c) ^ 2) * (∑ c : Fin q, (U c) ^ 2) +
          (∑ c : Fin q, (α c) ^ 2) * (∑ c : Fin q, (V c) ^ 2) := by
    rw [Finset.sum_add_distrib, mul_add]
  linarith

/-- Sharp Single-Row Mod-`q` DFT Bilinear Cone Bound (`Paper 7` Theorem 1.5(i)):
    Given residue-folded amplitudes `αFold, βFold : Fin q → Real` satisfying class-multiplicity
    bounds `∑ αFold^2 ≤ (M/q + 1) * normA2` and `∑ βFold^2 ≤ (K/q + 1) * normB2`, and any
    mod-`q` unitary DFT kernel `(Ere, Eim)` satisfying Parseval `= q * ∑ βFold^2`, the bilinear
    row magnitude squared is bounded by `q * (M/q + 1) * (K/q + 1) * normA2 * normB2`. -/
theorem mod_q_dft_bilinear_cone_single_row_bound
    {q M K : Nat} (αFold βFold : Fin q → Real)
    (Ere Eim : Fin q → Fin q → Real)
    {normA2 normB2 : Real}
    (hA : (∑ c : Fin q, (αFold c) ^ 2) ≤ ((M / q + 1 : Nat) : Real) * normA2)
    (hB : (∑ b : Fin q, (βFold b) ^ 2) ≤ ((K / q + 1 : Nat) : Real) * normB2)
    (hB_nn : 0 ≤ normB2)
    (hParseval :
      (∑ c : Fin q,
        ((∑ b : Fin q, βFold b * Ere c b) ^ 2 + (∑ b : Fin q, βFold b * Eim c b) ^ 2)) =
      (q : Real) * (∑ b : Fin q, (βFold b) ^ 2)) :
    (∑ c : Fin q, αFold c * (∑ b : Fin q, βFold b * Ere c b)) ^ 2 +
      (∑ c : Fin q, αFold c * (∑ b : Fin q, βFold b * Eim c b)) ^ 2 ≤
    ((q * (M / q + 1) * (K / q + 1) : Nat) : Real) * normA2 * normB2 := by
  let U : Fin q → Real := fun c => ∑ b : Fin q, βFold b * Ere c b
  let V : Fin q → Real := fun c => ∑ b : Fin q, βFold b * Eim c b
  have hcs := real_complex_fin_cauchy_schwarz αFold U V
  dsimp [U, V] at hcs
  rw [hParseval] at hcs
  have hAf_nn : 0 ≤ ∑ c : Fin q, (αFold c) ^ 2 :=
    Finset.sum_nonneg (fun c _ => sq_nonneg (αFold c))
  have hBf_nn : 0 ≤ ∑ b : Fin q, (βFold b) ^ 2 :=
    Finset.sum_nonneg (fun b _ => sq_nonneg (βFold b))
  have hqB :
      (q : Real) * (∑ b : Fin q, (βFold b) ^ 2) ≤
        (q : Real) * (((K / q + 1 : Nat) : Real) * normB2) :=
    mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg q)
  have hqKB_nn : 0 ≤ (q : Real) * (((K / q + 1 : Nat) : Real) * normB2) :=
    mul_nonneg (Nat.cast_nonneg q) (mul_nonneg (Nat.cast_nonneg _) hB_nn)
  have hprod :
      (∑ c : Fin q, (αFold c) ^ 2) * ((q : Real) * (∑ b : Fin q, (βFold b) ^ 2)) ≤
        (((M / q + 1 : Nat) : Real) * normA2) *
          ((q : Real) * (((K / q + 1 : Nat) : Real) * normB2)) :=
    mul_le_mul hA hqB (mul_nonneg (Nat.cast_nonneg q) hBf_nn)
      (le_trans hAf_nn hA |> fun h => by
        exact le_trans hAf_nn hA)
  have hcast :
      (((M / q + 1 : Nat) : Real) * normA2) *
        ((q : Real) * (((K / q + 1 : Nat) : Real) * normB2)) =
      ((q * (M / q + 1) * (K / q + 1) : Nat) : Real) * normA2 * normB2 := by
    push_cast; ring
  linarith

/-- Window-Summed Sub-Floor Bilinear Dispersion Theorem (`Paper 7` Theorem 1.5(i)):
    Across any sparse Farey window `Rwin` with `(Rwin.card : Real) ≤ 1 + (4 * R^2) / H`, if each
    row `r ∈ Rwin` satisfies `rowEnergy r ≤ rowCap * normA2 * normB2` and
    `(1 + 4 * R^2 / H) * rowCap < M * K` (`0 < normA2, 0 < normB2`), then the total window energy
    strictly breaks the black-box unexpanded floor `(M * K : Real) * normA2 * normB2`. -/
theorem sparse_farey_bilinear_window_sub_floor
    {ρ : Type*} (Rwin : Finset ρ) (rowEnergy : ρ → Real)
    {R H rowCap normA2 normB2 : Real} {M K : Nat}
    (hcard : (Rwin.card : Real) ≤ 1 + (4 * R ^ 2) / H)
    (hcap_nn : 0 ≤ rowCap) (hA : 0 < normA2) (hB : 0 < normB2)
    (hrow : ∀ r ∈ Rwin, rowEnergy r ≤ rowCap * normA2 * normB2)
    (hsub : (1 + (4 * R ^ 2) / H) * rowCap < ((M * K : Nat) : Real)) :
    (∑ r ∈ Rwin, rowEnergy r) < ((M * K : Nat) : Real) * normA2 * normB2 := by
  have hsum_le :
      (∑ r ∈ Rwin, rowEnergy r) ≤ (Rwin.card : Real) * (rowCap * normA2 * normB2) := by
    calc (∑ r ∈ Rwin, rowEnergy r)
        ≤ ∑ _r ∈ Rwin, (rowCap * normA2 * normB2) := Finset.sum_le_sum hrow
      _ = (Rwin.card : Real) * (rowCap * normA2 * normB2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hAB_pos : 0 < normA2 * normB2 := mul_pos hA hB
  have hcapAB_nn : 0 ≤ rowCap * normA2 * normB2 := by positivity
  have hcard_mul :
      (Rwin.card : Real) * (rowCap * normA2 * normB2) ≤
        (1 + (4 * R ^ 2) / H) * (rowCap * normA2 * normB2) :=
    mul_le_mul_of_nonneg_right hcard hcapAB_nn
  have hlt :
      (1 + (4 * R ^ 2) / H) * (rowCap * normA2 * normB2) <
        ((M * K : Nat) : Real) * (normA2 * normB2) := by
    have : (1 + (4 * R ^ 2) / H) * (rowCap * normA2 * normB2) =
        ((1 + (4 * R ^ 2) / H) * rowCap) * (normA2 * normB2) := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right hsub hAB_pos
  have hassoc : ((M * K : Nat) : Real) * (normA2 * normB2) =
      ((M * K : Nat) : Real) * normA2 * normB2 := by ring
  linarith

end GoldbachZfcReduction
