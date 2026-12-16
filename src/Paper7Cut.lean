import GoldbachZfcReduction.SignedRoughSieve
import GoldbachZfcReduction.UniversalZeroCone

/- Paper 7. Y is the integer part of the real cutoff. No asymptotic inputs. -/
namespace GoldbachZfcReduction.Paper7Cut
noncomputable section
open Finset ArithmeticFunction

def weight (d : ℕ) : ℝ := -((moebius d : ℝ) * Real.log (d : ℝ))

theorem weight_one : weight 1 = 0 := by simp [weight]

theorem kernel (m : ℕ) : ∑ d ∈ m.divisors, weight d = vonMangoldt m := by
  unfold weight
  rw [sum_neg_distrib]
  simpa [ArithmeticFunction.log_apply] using
    congrArg Neg.neg (ArithmeticFunction.sum_moebius_mul_log_eq (n := m))

def row (m E Y : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, if m/d ≤ E then (if Y < d then weight d else 0) else 0

def cell (m e Y : ℕ) : ℝ :=
  if e ∣ m then (if Y < m/e then weight (m/e) else 0) else 0

def layer (X E Y : ℕ) : ℝ :=
  ∑ e ∈ Icc 1 E, ∑ n ∈ Icc 1 (X-2), vonMangoldt n * cell (X-n) e Y

theorem static (m e : ℕ) (hm : 0 < m) :
    cell m e 0 = if e ∣ m then weight (m/e) else 0 := by
  by_cases hd : e ∣ m
  · have hp : 0 < m/e := Nat.div_pos (Nat.le_of_dvd hm hd) (Nat.pos_of_dvd_of_pos hd hm)
    simp [cell, hd, hp]
  · simp [cell, hd]

theorem moving (X n e Y : ℕ) (hn : 1 ≤ n) (he : 1 ≤ e) (hY : 1 ≤ Y) :
    (n ≤ X-2 ∧ Y < (X-n)/e) ↔ n ≤ X-e*(Y+1) := by
  have hh : 2 ≤ e*(Y+1) := by nlinarith
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le he, Nat.mul_comm (Y+1) e]
  omega

theorem swap (m E Y : ℕ) (hm : 0 < m) :
    ∑ e ∈ Icc 1 E, cell m e Y = row m E Y := by
  have hset : ((Icc 1 E).filter fun e => e ∣ m) =
      m.divisors.filter (fun e => e ≤ E) := by
    ext e
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2, hm.ne'⟩, h.1.2⟩,
      fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm, h.2⟩, h.1.1⟩⟩
  unfold cell row
  rw [← sum_filter, hset, sum_filter]
  rw [← Nat.sum_div_divisors m (fun e => if e ≤ E then
    (if Y < m/e then weight (m/e) else 0) else 0)]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.div_div_self (Nat.mem_divisors.mp hd).1 hm.ne']

theorem layer_eq (X E Y : ℕ) :
    layer X E Y = ∑ n ∈ Icc 1 (X-2), vonMangoldt n * row (X-n) E Y := by
  unfold layer
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨_,_⟩ := mem_Icc.mp hn
  rw [← mul_sum, swap _ _ _ (by omega)]

theorem row_diff (m E Y : ℕ) (hm : 0 < m) :
    row m E 0 - row m E Y =
      ∑ d ∈ (Icc 2 Y).filter (fun d => d ∣ m ∧ m ≤ d*E), weight d := by
  have hset : (Icc 2 Y).filter (fun d => d ∣ m ∧ m ≤ d*E) =
      m.divisors.filter (fun d => 2 ≤ d ∧ d ≤ Y ∧ m/d ≤ E) := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    by_cases hd : d ∣ m
    · have hp := Nat.pos_of_dvd_of_pos hd hm
      have hiff : m ≤ d*E ↔ m/d ≤ E := by
        conv_rhs => rw [← mul_le_mul_iff_of_pos_left hp, Nat.mul_div_cancel' hd]
      constructor
      · exact fun h => ⟨⟨hd, hm.ne'⟩, h.1.1, h.1.2, hiff.mp h.2.2⟩
      · exact fun h => ⟨⟨h.2.1,h.2.2.1⟩,hd,hiff.mpr h.2.2.2⟩
    · simp [hd]
  unfold row
  rw [hset, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm
  by_cases h : d = 1
  · simp [h, weight_one]
  have hh : 2 ≤ d := by omega
  by_cases hy : Y < d
  · simp [hp, hy, not_le.mpr hy]
  · simp [hp, hy, le_of_not_gt hy, hh]

/-- Exact signed Fubini flip. E can be arbitrary, including zero. -/
theorem fubini (X E Y : ℕ) :
    layer X E 0 - layer X E Y =
    ∑ d ∈ Icc 2 Y, weight d * ∑ n ∈ (Icc 1 (X-2)).filter
      (fun n => d ∣ X-n ∧ X-d*E ≤ n), vonMangoldt n := by
  simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
  conv_rhs => rw [sum_comm]
  rw [layer_eq, layer_eq, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨_,_⟩ := mem_Icc.mp hn
  rw [← mul_sub, row_diff _ _ _ (by omega), sum_filter, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  have hiff : X-n ≤ d*E ↔ X-d*E ≤ n := by omega
  simp only [hiff, mul_ite, mul_zero, mul_comm (vonMangoldt n), ite_mul, zero_mul]

def small (X Y : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (X-2), vonMangoldt n *
    ∑ d ∈ (X-n).divisors, if d ≤ Y then weight d else 0

theorem split_R (X Y : ℕ) :
    (∑ n ∈ Icc 1 (X-2), vonMangoldt n * vonMangoldt (X-n)) =
      small X Y + layer X ((X-2)/(Y+1)) Y := by
  unfold small
  rw [layer_eq, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  by_cases hn1 : n = 1
  · simp [hn1]
  obtain ⟨_,_⟩ := mem_Icc.mp hn
  rw [← mul_add, ← kernel (X-n), row, ← sum_add_distrib]
  apply congrArg (fun v : ℝ => vonMangoldt n * v)
  refine sum_congr rfl fun d hd => ?_
  by_cases h : Y < d
  · have hh : (X-n)/d ≤ (X-2)/(Y+1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < Y+1)]
      calc
        _ ≤ (X-n)/d * d := Nat.mul_le_mul_left _ h
        _ = X-n := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
        _ ≤ X-2 := by omega
    simp [h, hh, not_le.mpr h]
  · simp [h, le_of_not_gt h]

theorem higher_layers_vanish (m e Y : ℕ) (hp : Nat.Prime m) (he : 2 ≤ e) :
    cell m e Y = 0 := by
  by_cases hd : e ∣ m
  · rcases hp.eq_one_or_self_of_dvd e hd with h|h
    · omega
    · simp [cell, h, Nat.div_self hp.pos, weight_one]
  · simp [cell, hd]

end

#print axioms weight_one
#print axioms kernel
#print axioms static
#print axioms moving
#print axioms swap
#print axioms layer_eq
#print axioms row_diff
#print axioms fubini
#print axioms split_R
#print axioms higher_layers_vanish
end GoldbachZfcReduction.Paper7Cut
