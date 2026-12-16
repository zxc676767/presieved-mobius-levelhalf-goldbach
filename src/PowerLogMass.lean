import Paper7PowerCut

set_option autoImplicit false
namespace GoldbachZfcReduction.PowerLogMass
noncomputable section
open Finset Real ChebyshevBudget CollarReciprocal
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

def mass (n : ℕ) := ∑ d ∈ Icc 1 n, vonMangoldt d / (d:ℝ)

theorem lower_fact {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)*log n-n ≤ log (n.factorial:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have h := log_le_sub_one_of_pos (show (0:ℝ) < (n+1)/n by positivity)
    rw [log_div (by positivity) hp.ne',div_sub_one hp.ne',add_sub_cancel_left,
      le_div_iff₀ hp] at h
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne')]
    linarith

theorem upper_fact (n : ℕ) : log (n.factorial:ℝ) ≤ (n:ℝ)*log n := by
  rw [← log_factorial]
  apply (sum_le_sum (s:=Icc 1 n) (g:=fun _ => log n) (fun d hd =>
    log_le_log (by exact_mod_cast (mem_Icc.mp hd).1 : (0:ℝ)<d)
      (by exact_mod_cast (mem_Icc.mp hd).2))).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]

theorem loss (n : ℕ) :
    0 ≤ (n:ℝ)*mass n-log (n.factorial:ℝ) ∧
      (n:ℝ)*mass n-log (n.factorial:ℝ) ≤ 4*(n:ℝ) := by
  rw [mass,mul_sum,factorial_expansion (le_refl n),← sum_sub_distrib]
  have aux (d : ℕ) (hd : d ∈ Icc 1 n) :
      0 ≤ (n:ℝ)*(vonMangoldt d/d) - (↑(n/d:ℕ):ℝ)*vonMangoldt d ∧
      (n:ℝ)*(vonMangoldt d/d) - (↑(n/d:ℕ):ℝ)*vonMangoldt d ≤ vonMangoldt d := by
    have hp : 0 < d := (mem_Icc.mp hd).1
    have hp' : (0:ℝ) < d := by exact_mod_cast hp
    have h1 : (↑(n/d:ℕ):ℝ) ≤ (n:ℝ)/d := by
      rw [le_div_iff₀ hp']
      exact_mod_cast Nat.div_mul_le_self n d
    have h2 : (n:ℝ)/d ≤ (↑(n/d:ℕ):ℝ)+1 := by
      rw [div_le_iff₀ hp']
      exact_mod_cast ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (n/d))).le
    rw [show (n:ℝ)*(vonMangoldt d/d) = (n:ℝ)/d * vonMangoldt d by ring,← sub_mul]
    exact ⟨mul_nonneg (sub_nonneg.mpr h1) vonMangoldt_nonneg,
      mul_le_of_le_one_left vonMangoldt_nonneg (by linarith)⟩
  exact ⟨sum_nonneg fun d hd => (aux d hd).1,
    (sum_le_sum fun d hd => (aux d hd).2).trans (crude n)⟩

theorem approx {n : ℕ} (hn : 1 ≤ n) : |mass n - log n| ≤ 4 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,abs_le]
  constructor <;> linarith only [hp,lower_fact hn,upper_fact n,(loss n).1,(loss n).2]

theorem interval {Y n : ℕ} (hy : 1 ≤ Y) (hn : Y ≤ n) :
    |(∑ d ∈ Ioc Y n, vonMangoldt d/(d:ℝ)) - (log n-log Y)| ≤ 8 := by
  have he : mass n = mass Y + ∑ d ∈ Ioc Y n, vonMangoldt d/(d:ℝ) := by
    have hu : Icc 1 n = Icc 1 Y ∪ Ioc Y n := by ext; simp; omega
    rw [mass,hu,sum_union (by rw [disjoint_left]; simp; omega)]
    rfl
  have hh := abs_le.mp (approx hy)
  have ht := abs_le.mp (approx (hy.trans hn))
  rw [abs_le]
  constructor <;> linarith

end

#print axioms lower_fact
#print axioms upper_fact
#print axioms loss
#print axioms approx
#print axioms interval
end GoldbachZfcReduction.PowerLogMass
