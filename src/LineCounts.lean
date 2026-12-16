import GcdApprox

set_option autoImplicit false
namespace GoldbachZfcReduction.LineCounts
noncomputable section
open Finset Real Filter DivisorTail ReverseCycle
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def count (K m : ℕ) := ∑ a ∈ Icc 1 K, if a ∣ m then (1:ℝ) else 0

variable {M b N K X : ℕ}

theorem ratio_sum (M : ℕ) (hb : 0 < b) (K : ℕ) :
    (∑ a ∈ Icc 1 K, ratio M b a) ≤ tau b * (1+log K) := by
  apply le_trans (b:=∑ a ∈ Icc 1 K, ∑ r ∈ b.divisors, if r ∣ a then (r:ℝ)/(a:ℝ) else 0)
  · refine sum_le_sum fun a ha => ?_
    have hm : a.gcd b ∈ b.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hb.ne'⟩
    apply le_trans _ (single_le_sum (f:=fun r => if r ∣ a then (r:ℝ)/(a:ℝ) else 0)
      (fun r _ => by dsimp only;split <;> positivity) hm)
    dsimp only
    rw [if_pos (Nat.gcd_dvd_left a b),ratio]
    split
    · have hp : 0 < a := (mem_Icc.mp ha).1
      have hg := Nat.gcd_pos_of_pos_left b hp
      have he : (↑(a/(a.gcd b)):ℝ)*(a.gcd b) = a := by
        exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
      rw [← he,← div_div,div_right_comm,div_self (by positivity),one_div]
    positivity
  rw [sum_comm]
  apply (sum_le_sum fun r hr => GcdMass.column (Nat.pos_of_mem_divisors hr) K).trans
  rw [sum_const,nsmul_eq_mul,tau]

theorem progression (hb : 0 < b) (hn : b*N < M) (K : ℕ) :
    ∑ j ∈ Ioc 0 N, count K (M-b*j) ≤ N*(tau b*(1+log K)) + K := by
  unfold count
  rw [sum_comm]
  apply le_trans (b:=∑ a ∈ Icc 1 K, (N*ratio M b a + 1))
  · refine sum_le_sum fun a ha => ?_
    have h := (abs_le.mp (discrepancy (mem_Icc.mp ha).1 hn)).2
    linarith
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
  exact add_le_add (mul_le_mul_of_nonneg_left (ratio_sum M hb K) (Nat.cast_nonneg _)) le_rfl

theorem basic (K m : ℕ) : 0 ≤ count K m ∧ count K m ≤ K := by
  refine ⟨sum_nonneg fun _ _ => by split <;> norm_num,?_⟩
  apply le_trans (b:=∑ _a ∈ Icc 1 K, (1:ℝ))
  · exact sum_le_sum fun _ _ => by split <;> norm_num
  simp

theorem truncated (hk : K ≤ X) (m : ℕ) :
    |GcdTruncate.approx K m| ≤ log X * count K m := by
  rw [GcdTruncate.approx,count,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun a ha => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp ha
  split
  · have hm : |(ArithmeticFunction.moebius a:ℝ)| ≤ 1 :=
      by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=a)
    have hp : (0:ℝ) < a := by exact_mod_cast (show 0 < a from h1)
    have ht := log_le_log hp (Nat.cast_le.mpr h2)
    have hu := log_le_log (hp.trans_le (Nat.cast_le.mpr h2)) (Nat.cast_le.mpr hk)
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht),mul_one]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr ht) hm).trans
      ((sub_le_self _ (log_natCast_nonneg _)).trans hu)
  simp

end

#print axioms ratio_sum
#print axioms progression
#print axioms basic
#print axioms truncated
end GoldbachZfcReduction.LineCounts
