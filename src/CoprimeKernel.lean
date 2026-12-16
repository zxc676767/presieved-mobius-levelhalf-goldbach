import CommonInputs

/- Remove the coprimality condition and the totient weight simultaneously.
   The kernel below has no von Mangoldt or additive correlation input. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.CoprimeKernel
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction

def G (m : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n.Coprime m then (moebius n:ℝ)*n/n.totient else 0
  map_zero' := by simp

def factor (m p : ℕ) : ℝ := if p ∣ m then 1 else -1/((p:ℝ)-1)
def H (m : ℕ) : ArithmeticFunction ℝ := prodPrimeFactors (factor m)

theorem g_apply (m n : ℕ) :
    G m n = if n.Coprime m then (moebius n:ℝ)*n/n.totient else 0 := rfl

theorem g_mult (m : ℕ) : IsMultiplicative (G m) := by
  constructor
  · simp [g_apply]
  intro a b hab
  rw [g_apply,g_apply,g_apply]
  by_cases ha : Nat.Coprime a m
  · by_cases hb : Nat.Coprime b m
    · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨ha,hb⟩),if_pos ha,if_pos hb,Nat.totient_mul hab,
        isMultiplicative_moebius.map_mul_of_coprime hab,Nat.cast_mul,Nat.cast_mul,Int.cast_mul]
      ring
    · rw [if_neg (fun h => hb (Nat.coprime_mul_iff_left.mp h).2),if_neg hb,mul_zero]
  · rw [if_neg (fun h => ha (Nat.coprime_mul_iff_left.mp h).1),if_neg ha,zero_mul]

theorem prime_value (m : ℕ) {p : ℕ} (hp : p.Prime) : 1 + G m p = factor m p := by
  rw [g_apply,factor]
  by_cases h : p ∣ m
  · rw [if_neg (fun h1 => hp.coprime_iff_not_dvd.mp h1 h),if_pos h,add_zero]
  rw [if_pos (hp.coprime_iff_not_dvd.mpr h),if_neg h,moebius_apply_prime hp,Nat.totient_prime hp,
    Nat.cast_sub hp.one_le,Nat.cast_one,Int.cast_neg,Int.cast_one]
  have hh : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  field_simp [show (p:ℝ)-1 ≠ 0 by linarith]
  ring

theorem euler (m : ℕ) : H m = G m * (zeta : ArithmeticFunction ℝ) := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (IsMultiplicative.prodPrimeFactors (factor m)) _ ((g_mult m).mul isMultiplicative_zeta.natCast)).mpr
  intro p i hp
  by_cases hi : i=0
  · simp [hi,H,g_apply]
  have hn := pow_ne_zero i hp.ne_zero
  rw [prodPrimeFactors_apply hn,Nat.primeFactors_prime_pow hi hp,prod_singleton,coe_mul_zeta_apply]
  have he : ({1,p} : Finset ℕ) ⊆ (p^i).divisors := by
    intro d hd
    rw [Nat.mem_divisors]
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact ⟨one_dvd _,hn⟩
    · exact ⟨dvd_pow_self _ hi,hn⟩
  have hs : (∑ d ∈ ({1,p}:Finset ℕ), G m d) = ∑ d ∈ (p^i).divisors, G m d := by
    apply sum_subset he
    intro d hd h
    have hns : ¬ Squarefree d := by
      intro hsf
      have ht := (hsf.dvd_pow_iff_dvd hi).mp (Nat.mem_divisors.mp hd).1
      exact h (by simpa only [mem_insert,mem_singleton] using hp.eq_one_or_self_of_dvd d ht)
    simp [g_apply,moebius_eq_zero_of_not_squarefree hns]
  rw [← hs,sum_pair (Ne.symm hp.ne_one),(g_mult m).map_one,prime_value m hp]

theorem invert (m : ℕ) :
    H m * (moebius : ArithmeticFunction ℝ) = G m := by
  rw [euler,mul_assoc,coe_zeta_mul_coe_moebius,mul_one]

def ordinary (u : ℕ) := ∑ k ∈ Icc 1 u, (moebius k:ℝ)/(k:ℝ)

theorem divisor_identity (m : ℕ) {n : ℕ} (hn : 0 < n) :
    (if n.Coprime m then (moebius n:ℝ)/(n.totient:ℝ) else 0) =
      ∑ d ∈ n.divisors, (H m d/(d:ℝ))*((moebius (n/d):ℝ)/((n/d:ℕ):ℝ)) := by
  have he := congrArg (fun f : ArithmeticFunction ℝ => f n) (invert m)
  dsimp only at he
  simp only [mul_apply,intCoe_apply] at he
  rw [Nat.sum_divisorsAntidiagonal (fun d k => H m d * (moebius k:ℝ))] at he
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    _ = G m n / (n:ℝ) := by
      rw [g_apply]
      split
      · have ht : (n.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
        field_simp
        ring
      · simp
    _ = _ := by
      rw [← he,sum_div]
      refine sum_congr rfl fun d hd => ?_
      rw [div_mul_div_comm,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]

theorem exchange (u : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 u, ∑ d ∈ n.divisors, f d (n/d)) =
      ∑ d ∈ Icc 1 u, ∑ k ∈ Icc 1 (u/d), f d k := by
  have hs : ∀ n ∈ Icc 1 u, n.divisors = (Icc 1 u).filter (fun d => d ∣ n) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    ext d
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hl,(Nat.le_of_dvd hl h.1).trans hu⟩,h.1⟩,
      fun h => ⟨h.2,(show 0 < n from hl).ne'⟩⟩
  calc
    _ = ∑ n ∈ Icc 1 u, ∑ d ∈ Icc 1 u, if d ∣ n then f d (n/d) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [hs n hn,sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      have hp := (mem_Icc.mp hd).1
      rw [← sum_filter,DivisorTail.multiples 0 u hp (fun n => f d (n/d)),
        Nat.zero_div,zero_add,Nat.Ico_succ_right]
      exact sum_congr rfl fun k _ => by rw [Nat.mul_div_cancel _ hp]

theorem transfer (m u : ℕ) :
    Paper7Square.plain m u = ∑ d ∈ Icc 1 u, H m d / (d:ℝ) * ordinary (u/d) := by
  rw [Paper7Square.plain,sum_filter]
  simp_rw [ordinary,mul_sum]
  rw [← exchange u (fun d k => H m d/(d:ℝ)*((moebius k:ℝ)/(k:ℝ)))]
  exact sum_congr rfl fun _ h => divisor_identity m (mem_Icc.mp h).1

end

#print axioms exchange
#print axioms transfer
#print axioms g_apply
#print axioms g_mult
#print axioms prime_value
#print axioms euler
#print axioms invert
#print axioms divisor_identity
end GoldbachZfcReduction.CoprimeKernel
