import RootCorr
import RootPrefix

set_option autoImplicit false
namespace GoldbachZfcReduction.RootExpand
noncomputable section
open Finset Real Filter RootProducts RootPrefix RootCorr WeightedPan
open scoped Classical

open ArithmeticFunction (moebius)

def stop (X D t b : ℕ) := min t (X-b*(D+1))

def block (X Y Z R D t b a : ℕ) : ℝ :=
  -(moebius a:ℝ) * corr X Y Z R (b*a^2) (stop X D t b)

variable {X Y Z R D t b a n : ℕ}

theorem threshold (hb : 0 < b) (hn : 0 < n) :
    n ≤ stop X D t b ↔ n ≤ t ∧ D < (X-n)/b := by
  rw [stop,le_min_iff,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le hb,mul_comm (D+1)]
  have hp := Nat.mul_pos hb (Nat.succ_pos D)
  change 0 < b*(D+1) at hp
  have hh : n ≤ X-b*(D+1) ↔ b*(D+1) ≤ X-n := by omega
  exact and_congr_right fun _ => hh

theorem entry (hb : 0 < b) (hn : n ∈ products X Y Z R) (D t : ℕ) :
    (if n ≤ t then term X D b n else 0) =
      ∑ a ∈ Icc 1 X, -(moebius a:ℝ)*summand X (b*a^2) (stop X D t b) n := by
  have hp := (bounds hn).1
  have ht := threshold (X:=X) (D:=D) (t:=t) hb (show 0 < n by omega)
  by_cases hv : n ≤ t ∧ b ∣ X-n ∧ D < (X-n)/b
  · obtain ⟨hl,hd,hu⟩ := hv
    rw [if_pos hl,term,if_pos ⟨hd,hu⟩,RootMobius.expand (Nat.zero_lt_of_lt hu)
      ((Nat.div_le_self _ _).trans (Nat.sub_le X n))]
    refine sum_congr rfl fun a _ => ?_
    have he : a^2 ∣ (X-n)/b ↔ b*a^2 ∣ X-n := by
      rw [← Nat.mul_dvd_mul_iff_left hb,Nat.mul_div_cancel' hd]
    simp only [summand,ht.mpr ⟨hl,hu⟩,true_and,← Nat.div_div_eq_div_mul]
    by_cases ha : b*a^2 ∣ X-n <;> simp [he,ha]
  have hz : (if n ≤ t then term X D b n else 0) = 0 := by
    by_cases hl : n ≤ t
    · rw [if_pos hl,term,if_neg (fun h => hv ⟨hl,h⟩)]
    exact if_neg hl
  rw [hz]
  symm
  refine sum_eq_zero fun a _ => ?_
  have he : ¬ (n ≤ stop X D t b ∧ b*a^2 ∣ X-n) := fun h =>
    hv ⟨(ht.mp h.1).1,dvd_trans (dvd_mul_right b (a^2)) h.2,(ht.mp h.1).2⟩
  rw [summand,if_neg he,mul_zero]

theorem identity (X Y Z R D u t : ℕ) (ht : t ≤ X) :
    PairPrefix.sum X Y Z R D u t =
      ∑ b ∈ Ioc u (dual X D), ∑ a ∈ Icc 1 X, block X Y Z R D t b a := by
  rw [RootPrefix.identity X Y Z R D u t ht]
  refine sum_congr rfl fun b hb => ?_
  simp only [block,corr,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun n hn => entry (Nat.zero_lt_of_lt (mem_Ioc.mp hb).1) hn D t

end

#print axioms threshold
#print axioms entry
#print axioms identity
end GoldbachZfcReduction.RootExpand
