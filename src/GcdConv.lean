import GcdKernel

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdConv
noncomputable section
open Finset Real Filter GcdKernel CoprimeKernel LogMoment AnchorHarmonic ReverseCycle ReverseModel Paper7Cut
open ArithmeticFunction (moebius moebius_eq_zero_of_not_squarefree abs_moebius_le_one mul_apply intCoe_apply coe_mul_zeta_apply)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def total (X a u : ℕ) := ∑ n ∈ Icc 1 u, GcdKernel.val X a n
def smooth (X a u : ℕ) := ∑ d ∈ Icc 1 u, item X a d * harm (X/d)

theorem entry_le (X a : ℕ) {d : ℕ} (hd : 0 < d) : |item X a d| ≤ 1 := by
  rw [item,entry,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),div_le_iff₀ (by positivity),one_mul]
  split
  · have h : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=d)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (d.gcd a))]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) h).trans
      (Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)))
  rw [abs_zero];positivity

theorem moment_eq (X a D : ℕ) : avg X a D = -moment (item X a) D := by
  have he : (∑ d ∈ Icc 2 D, weight d * ratio X a d) =
      ∑ d ∈ Icc 1 D, weight d * ratio X a d := by
    apply sum_subset (Icc_subset_Icc (by decide : 1 ≤ 2) le_rfl)
    intro d hd hh
    have h : d=1 := by simp only [mem_Icc] at hd hh;omega
    rw [h,weight_one,zero_mul]
  rw [avg,he,moment,← sum_neg_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hp : 0 < d := (mem_Icc.mp hd).1
  rw [weight,ratio,item,entry]
  split
  · have hg := Nat.gcd_pos_of_pos_left a hp
    have ht : 0 < d/(d.gcd a) := Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _)) hg
    have hh : (↑(d/(d.gcd a)):ℝ)*(d.gcd a) = d := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left d a)
    rw [← hh]
    field_simp;ring
  ring

theorem expand (X a n : ℕ) :
    item X a n = ∑ d ∈ n.divisors, GcdKernel.val X a d*((moebius (n/d):ℝ)/((n/d:ℕ):ℝ)) := by
  have he := congrArg (fun f : ArithmeticFunction ℝ => f n) (invert X a)
  dsimp only at he
  simp only [mul_apply,intCoe_apply] at he
  rw [Nat.sum_divisorsAntidiagonal (fun d k => GcdKernel.G X a d * (moebius k:ℝ))] at he
  rw [item,← he,sum_div]
  refine sum_congr rfl fun d hd => ?_
  rw [GcdKernel.val,div_mul_div_comm,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]

theorem transfer (X a u : ℕ) :
    partialSum (item X a) u = ∑ d ∈ Icc 1 u, GcdKernel.val X a d * ordinary (u/d) := by
  simp_rw [ordinary,mul_sum]
  rw [← exchange u (fun d k => GcdKernel.val X a d*((moebius k:ℝ)/(k:ℝ)))]
  exact sum_congr rfl fun n _ => expand X a n

theorem harmonic (X a : ℕ) : total X a X = smooth X a X := by
  unfold total smooth
  calc
    _ = ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, item X a d * (↑(n/d:ℕ):ℝ)⁻¹ := by
      refine sum_congr rfl fun n hn => ?_
      rw [GcdKernel.val,GcdKernel.euler,coe_mul_zeta_apply,sum_div]
      refine sum_congr rfl fun d hd => ?_
      rw [item,← div_eq_mul_inv,div_div,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    _ = _ := by
      rw [exchange X (fun d k => item X a d * (k:ℝ)⁻¹)]
      simp only [harm,mul_sum]

end

#print axioms entry_le
#print axioms moment_eq
#print axioms expand
#print axioms transfer
#print axioms harmonic
end GoldbachZfcReduction.GcdConv
