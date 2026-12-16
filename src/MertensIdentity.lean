import PrefixPNT

/- Exact Möbius and von Mangoldt relations with no asymptotic hypotheses. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.MertensIdentity
noncomputable section
open Finset ArithmeticFunction LogMoment CoprimeKernel ModThree
open scoped ArithmeticFunction

def mu (n : ℕ) := (moebius n : ℝ)
def S (n : ℕ) := partialSum mu n
def errorWeight (k : ℕ) := vonMangoldt k - 1

theorem unit (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  exact_mod_cast abs_moebius_le_one (n:=d)

theorem floor_sum {X : ℕ} (hx : 1 ≤ X) :
    (∑ d ∈ Icc 1 X, mu d * (↑(X/d:ℕ):ℝ)) = 1 := by
  have hv : ∀ n : ℕ, (∑ d ∈ n.divisors, mu d) = if n=1 then 1 else 0 := by
    intro n
    have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
      (coe_moebius_mul_coe_zeta (R:=ℝ))
    simpa only [coe_mul_zeta_apply,intCoe_apply,one_apply,mu] using h
  have he := exchange X (fun d _ => mu d)
  simp only [hv,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at he
  rw [sum_ite_eq',if_pos (mem_Icc.mpr ⟨le_rfl,hx⟩)] at he
  exact (sum_congr rfl fun d _ => mul_comm _ _).trans he.symm

theorem derivative (n : ℕ) :
    (∑ d ∈ n.divisors, mu d * vonMangoldt (n/d)) = -(mu n * Real.log n) := by
  let W : ArithmeticFunction ℝ := ⟨Paper7Cut.weight,by simp [Paper7Cut.weight]⟩
  have hw : W * (zeta : ArithmeticFunction ℝ) = vonMangoldt := by
    ext i
    rw [coe_mul_zeta_apply]
    exact Paper7Cut.kernel i
  have hv : (moebius : ArithmeticFunction ℝ) * vonMangoldt = W := by
    rw [← hw,mul_comm,mul_assoc,coe_zeta_mul_coe_moebius,mul_one]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) hv
  dsimp only at h
  simp only [mul_apply,intCoe_apply] at h
  rw [Nat.sum_divisorsAntidiagonal (fun d k => (moebius d:ℝ) * vonMangoldt k)] at h
  exact h

theorem moment_sum (X : ℕ) :
    (∑ d ∈ Icc 1 X, mu d * psi (X/d)) = -moment mu X := by
  unfold psi moment
  simp_rw [mul_sum]
  rw [← exchange X (fun d k => mu d * vonMangoldt k)]
  simp_rw [derivative,sum_neg_distrib]

theorem error_sum (t : ℕ) : partialSum errorWeight t = err t := by
  simp [partialSum,errorWeight,err,psi,sum_sub_distrib,Nat.card_Icc]

theorem recurrence {X : ℕ} (hx : 1 ≤ X) :
    S X*Real.log X = -drift mu X - 1 - ∑ d ∈ Icc 1 X, mu d*err (X/d) := by
  simp only [err,mul_sub,sum_sub_distrib,moment_sum,floor_sum hx,drift,S]
  ring

end

#print axioms unit
#print axioms floor_sum
#print axioms derivative
#print axioms moment_sum
#print axioms error_sum
#print axioms recurrence
end GoldbachZfcReduction.MertensIdentity
