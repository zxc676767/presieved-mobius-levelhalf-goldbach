import DeletedPowers
import Mathlib.Data.Nat.Choose.Sum

/- An elementary finite Chebyshev estimate with explicit constants.
   The proof counts multiples in log(n!) and compares central binomials. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.ChebyshevBudget
noncomputable section
open Finset ArithmeticFunction

def psiSum (n : ℕ) := ∑ d ∈ Icc 1 n, vonMangoldt d

theorem multiple_count (n d : ℕ) (hd : 0 < d) :
    ((Icc 1 n).filter (fun k => d ∣ k)).card = n/d := by
  have he : ((Icc 1 n).filter (fun k => d ∣ k)) =
      (Icc 1 (n/d)).image (fun j => j*d) := by
    ext k
    simp only [mem_filter,mem_image,mem_Icc]
    constructor
    · rintro ⟨⟨hk,hkn⟩,hdv⟩
      refine ⟨k/d,⟨Nat.div_pos (Nat.le_of_dvd hk hdv) hd,?_⟩,Nat.div_mul_cancel hdv⟩
      rw [Nat.le_div_iff_mul_le hd,Nat.div_mul_cancel hdv]
      exact hkn
    · rintro ⟨j,⟨hj,hjn⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hj hd,(Nat.le_div_iff_mul_le hd).mp hjn⟩,dvd_mul_left _ _⟩
  have hin : Function.Injective (fun j : ℕ => j*d) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd h
  rw [he,card_image_of_injective _ hin,Nat.card_Icc,Nat.add_sub_cancel]

theorem log_factorial (n : ℕ) :
    ∑ k ∈ Icc 1 n, Real.log (k:ℝ) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),ih,Nat.factorial_succ,Nat.cast_mul,
        Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne'),add_comm]

theorem factorial_expansion {n L : ℕ} (hn : n ≤ L) :
    Real.log (n.factorial : ℝ) =
      ∑ d ∈ Icc 1 L, ((n/d : ℕ) : ℝ) * vonMangoldt d := by
  have he : ∀ k ∈ Icc 1 n, Real.log (k:ℝ) =
      ∑ d ∈ Icc 1 L, if d ∣ k then vonMangoldt d else 0 := by
    intro k hk
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    have heq : (Icc 1 L).filter (fun d => d ∣ k) = k.divisors := by
      ext d
      simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 hk1,(Nat.le_of_dvd hk1 h.1).trans (hk2.trans hn)⟩,h.1⟩⟩
    rw [← sum_filter,heq,vonMangoldt_sum]
  rw [← log_factorial, sum_congr rfl he, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,multiple_count _ _ (mem_Icc.mp hd).1]

theorem central_log (k : ℕ) :
    Real.log ((k+k).factorial:ℝ) - 2*Real.log (k.factorial:ℝ) ≤
      (2:ℝ)*k*Real.log 2 := by
  have hc : (k+k).choose k ≤ 2^(k+k) := by
    rw [← Nat.sum_range_choose]
    exact single_le_sum (f := fun j => (k+k).choose j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : k < k+k+1))
  have hp : 0 < ((k+k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ k+k)
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hbound := Real.log_le_log hp (show ((k+k).choose k : ℝ) ≤ 2^(k+k) by exact_mod_cast hc)
  rw [Real.log_pow,Nat.cast_add] at hbound
  rw [← Nat.add_choose_mul_factorial_mul_factorial k k,Nat.cast_mul,Nat.cast_mul,
      Real.log_mul (mul_pos hp hf).ne' hf.ne',Real.log_mul hp.ne' hf.ne']
  linarith

theorem doubling (k : ℕ) :
    psiSum (k+k) - psiSum k ≤ (2:ℝ)*k*Real.log 2 := by
  have hset : (Icc 1 (k+k)).filter (fun d => d ≤ k) = Icc 1 k := by
    ext d
    simp only [mem_filter,mem_Icc]
    omega
  apply le_trans _ (central_log k)
  rw [factorial_expansion (le_refl (k+k)), factorial_expansion (by omega : k ≤ k+k),mul_sum,
      psiSum,psiSum,← hset,sum_filter,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun d hd => ?_
  have hp : 0 < d := (mem_Icc.mp hd).1
  by_cases h : d ≤ k
  · rw [if_pos h,sub_self,sub_nonneg,← mul_assoc]
    have he : 2*(k/d) ≤ (k+k)/d := by
      rw [Nat.le_div_iff_mul_le hp, mul_assoc]
      have := Nat.div_mul_le_self k d
      omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) vonMangoldt_nonneg
  · have h1 : 1 ≤ (k+k)/d := Nat.div_pos (mem_Icc.mp hd).2 hp
    rw [if_neg h,Nat.div_eq_of_lt (by omega : k < d),Nat.cast_zero,zero_mul,
        mul_zero,sub_zero,sub_zero]
    exact le_mul_of_one_le_left vonMangoldt_nonneg (by exact_mod_cast h1)

theorem mono {a b : ℕ} (hab : a ≤ b) : psiSum a ≤ psiSum b := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans hab⟩
  · exact fun _ _ _ => vonMangoldt_nonneg

theorem chebyshev (n : ℕ) : psiSum n ≤ 4*Real.log 2*(n:ℝ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have aux : ∀ j : ℕ, 0 < j → psiSum j ≤ 4*Real.log 2*((j:ℝ)-1) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases he : j = 1
      · simp [he,psiSum]
      let k := (j+1)/2
      have hk : k < j := by unfold k; omega
      have hk' : 0 < k := by unfold k; omega
      have hle : j ≤ k+k := by unfold k; omega
      have hu : 3*k ≤ 2*j := by unfold k; omega
      have hc : 3*(k:ℝ) ≤ 2*j := by exact_mod_cast hu
      linarith [mono hle, doubling k, ih k hk hk', mul_le_mul_of_nonneg_right hc hlog.le]
  by_cases hn : n = 0
  · simp [hn,psiSum]
  · linarith [aux n (by omega)]

end

#print axioms multiple_count
#print axioms log_factorial
#print axioms factorial_expansion
#print axioms central_log
#print axioms doubling
#print axioms mono
#print axioms chebyshev
end GoldbachZfcReduction.ChebyshevBudget
