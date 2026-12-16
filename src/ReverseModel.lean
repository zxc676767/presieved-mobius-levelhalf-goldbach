import ReverseCycle
import ReverseAbel

set_option autoImplicit false
namespace GoldbachZfcReduction.ReverseModel
noncomputable section
open Finset Real Filter ReverseCycle ReversePrime LevelHalf RoughTail Paper7Cut WeightedPan
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def avg (X q D : ℕ) := ∑ d ∈ Icc 2 D, weight d * ratio X q d
def bias (X q D : ℕ) := q*localFactor X q - avg X q D
def cost (X q D : ℕ) := fee X q + D * log X
def fluct (X q D b : ℕ) := highPart (X-q*b) D - bias X q D

variable {X q N D : ℕ}

theorem lowBound (hn : q*N < X) (hd : D ≤ X) :
    |∑ b ∈ Ioc 0 N, (low (X-q*b) D - avg X q D)| ≤ D * log X := by
  unfold low avg
  simp only [← sum_sub_distrib (s:=Icc 2 D)]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _d ∈ Icc 2 D, log X)
  · refine sum_le_sum fun d hm => ?_
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    have he : (∑ b ∈ Ioc 0 N, ((if d ∣ X-q*b then weight d else 0) - weight d * ratio X q d)) =
        weight d * ((∑ b ∈ Ioc 0 N, if d ∣ X-q*b then (1:ℝ) else 0) - N*ratio X q d) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,mul_sub,mul_sum]
      simp only [mul_ite,mul_one,mul_zero,mul_left_comm (weight d) (N:ℝ)]
    rw [he,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (discrepancy (by omega : 0 < d) hn)).trans
      (BadModulus.weight_bound (by omega) (hu.trans hd))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (Icc 2 D).card ≤ D by rw [Nat.card_Icc];omega))
    (log_natCast_nonneg X)

theorem centered (he : Even X) (hq : 0 < q) (hs : Squarefree q) (hn : q*N < X) (hd : D ≤ X) :
    |∑ b ∈ Ioc 0 N, fluct X q D b| ≤ cost X q D := by
  have ht : (∑ b ∈ Ioc 0 N, fluct X q D b) =
      (∑ b ∈ Ioc 0 N, (vonMangoldt (X-q*b) - q*localFactor X q)) -
      ∑ b ∈ Ioc 0 N, (low (X-q*b) D - avg X q D) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun b hb => ?_
    have hi := (Nat.mul_le_mul_left q (mem_Ioc.mp hb).2).trans_lt hn
    rw [fluct,bias,RoughTail.split (by omega : 0 < X-q*b) D];ring
  rw [ht]
  exact (abs_sub _ _).trans (add_le_add (estimateSum he hq hs hn) (lowBound hn hd))

theorem nonnegative (X q D : ℕ) : 0 ≤ cost X q D :=
  add_nonneg (ReversePrime.nonneg _ _) (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))

theorem weighted (he : Even X) (hq : 0 < q) (hs : Squarefree q) (hn : q*N < X) (hd : D ≤ X)
    {L : ℕ} {w : ℕ → ℝ} (hw : ∀ i ∈ Ioc L N, 0 ≤ w i ∧ w i ≤ 2)
    (ha : ∀ i ∈ Ioc L N, ∀ j ∈ Ioc L N, i ≤ j → w j ≤ w i) :
    |∑ b ∈ Ioc L N, w b * fluct X q D b| ≤ 4 * cost X q D := by
  apply le_trans (ReverseAbel.estimate (nonnegative X q D) (by norm_num : (0:ℝ) ≤ 2)
    (fun t h => centered he hq hs ((Nat.mul_le_mul_left q h).trans_lt hn) hd) hw ha)
  exact le_of_eq (by ring)

end

#print axioms lowBound
#print axioms centered
#print axioms nonnegative
#print axioms weighted
end GoldbachZfcReduction.ReverseModel
