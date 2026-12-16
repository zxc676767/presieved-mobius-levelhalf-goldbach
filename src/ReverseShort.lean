import ReverseModel
import ReverseRange

set_option autoImplicit false
namespace GoldbachZfcReduction.ReverseShort
noncomputable section
open Finset Real Filter ReverseRange ReverseModel Paper7Cut WeightedPan RoughTail
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def batch (X Y R Z p a : ℕ) (f : ℕ → ℝ) :=
  log p * weight a * ∑ b ∈ Ioc (lower Y Z R p/a) (upper X R p/a), slope p (a*b) * f b

def raw (X Y R Z D p a : ℕ) := batch X Y R Z p a (fun b => highPart (X-p*a*b) D)
def smooth (X Y R Z D p a : ℕ) := batch X Y R Z p a (fun _ => bias X (p*a) D)

variable {X Y R Z D U p a : ℕ}

theorem exchange (X Y Z R D U p : ℕ) :
    log p * (∑ m ∈ Ioc (lower Y Z R p) (upper X R p), slope p m * highPart (X-p*m) D * low m U) =
      ∑ a ∈ Icc 2 U, raw X Y R Z D p a := by
  simp only [low,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have hpos : 0 < a := by linarith [(mem_Icc.mp ha).1]
  let f (m : ℕ) := log p * (slope p m * highPart (X-p*m) D * weight a)
  rw [show (∑ m ∈ Ioc (lower Y Z R p) (upper X R p),
      log p * (slope p m * highPart (X-p*m) D * (if a ∣ m then weight a else 0))) =
      ∑ m ∈ (Ioc (lower Y Z R p) (upper X R p)).filter (fun m => a ∣ m), f m by
        rw [sum_filter];simp [f,mul_ite],reindex hpos,raw,batch,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold f
  rw [Nat.mul_assoc p a b];ring

theorem one (he : Even X) (hx : 2 ≤ X) (hy : 1 ≤ log Y) (hd : D ≤ X)
    (hu : U ≤ Y) (hp : p ∈ outer X Y Z) (ha : a ∈ Icc 2 U) (R : ℕ) :
    |raw X Y R Z D p a - smooth X Y R Z D p a| ≤ 4*(log X)^2 * cost X (p*a) D := by
  obtain ⟨h1,h2,h3,h4⟩ := prime hp
  obtain ⟨hl,hh⟩ := mem_Icc.mp ha
  have hpos : 0 < a := by omega
  have hn := nonnegative X (p*a) D
  by_cases hs : Squarefree a
  · have hj (i : ℕ) (hi : i ∈ Ioc (lower Y Z R p/a) (upper X R p/a)) : Y < a*i :=
      (mem_Ioc.mp ((membership h1.pos h3).mp ((divide hpos _ _ i).mp hi)).1).1
    have hw := weighted he (Nat.mul_pos h1.pos hpos) (sqfree hu hp ha hs)
      (small (R:=R) h1.pos hx) hd (w:=fun i => slope p (a*i))
      (L:=lower Y Z R p/a) (fun i hi => bounds hy h2 (hj i hi))
      (fun i hi _ _ hij => decreasing hy (hj i hi) (Nat.mul_le_mul_left a hij) p)
    have hr : |log p * weight a| ≤ (log X)^2 := by
      rw [abs_mul,abs_of_nonneg (log_natCast_nonneg _),sq]
      exact mul_le_mul (log_le_log (by exact_mod_cast h1.pos) (by exact_mod_cast h4))
        (BadModulus.weight_bound hpos (by omega)) (abs_nonneg _) (log_natCast_nonneg _)
    rw [raw,smooth,batch,batch,← mul_sub,← sum_sub_distrib,abs_mul]
    simp only [← mul_sub]
    exact (mul_le_mul hr hw (abs_nonneg _) (sq_nonneg _)).trans (le_of_eq (by ring))
  simp only [raw,smooth,batch,weight,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs,
    Int.cast_zero,zero_mul,neg_zero,mul_zero,sub_self,abs_zero]
  positivity

theorem totalError (he : Even X) (hx : 2 ≤ X) (hy : 1 ≤ log Y) (hd : D ≤ X)
    (hu : U ≤ Y) (Z R : ℕ) :
    (∑ p ∈ outer X Y Z, ∑ a ∈ Icc 2 U, |raw X Y R Z D p a - smooth X Y R Z D p a|) ≤
      4*(log X)^2 * ∑ q ∈ Icc 1 (Z*U), cost X q D := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (total (X:=X) (Z:=Z) hu (f:=fun q => cost X q D) (fun _ => nonnegative ..)) (by positivity))
  simp only [mul_sum]
  exact sum_le_sum fun p hp => sum_le_sum fun a ha => one he hx hy hd hu hp ha R

end

#print axioms exchange
#print axioms one
#print axioms totalError
end GoldbachZfcReduction.ReverseShort
