import GcdOne
import GcdRows

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdTruncate
noncomputable section
open Finset Real Filter ReverseShort ReverseRange ReverseLift Paper7Cut RoughTail
open ArithmeticFunction (moebius)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def approx (U m : ℕ) := ∑ a ∈ Icc 1 U,
  if a ∣ m then (moebius a:ℝ)*(log U - log a) else 0

def coeff (U a : ℕ) := 1 - log U / log a
def rest (U m : ℕ) := ∑ a ∈ Icc 2 U, if a ∣ m then weight a * coeff U a else 0

theorem split {U : ℕ} (hu : 1 ≤ U) (m : ℕ) :
    approx U m = log U + rest U m := by
  have he : Icc 1 U = insert 1 (Icc 2 U) := by
    ext a
    simp only [mem_insert,mem_Icc];omega
  rw [approx,he,sum_insert (by simp),if_pos (one_dvd _),Nat.cast_one,log_one,sub_zero,
    ArithmeticFunction.moebius_apply_one,Int.cast_one,one_mul,rest]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  have hg := log_pos (by exact_mod_cast (show 1 < a from (mem_Icc.mp ha).1) : (1:ℝ) < a)
  rw [weight,coeff]
  split
  · field_simp
    ring
  rfl

theorem size {X U a : ℕ} (hl : 1 ≤ log X) (hu : U ≤ X) (ha : a ∈ Icc 2 U) :
    |coeff U a| ≤ 3*log X := by
  obtain ⟨ha',haU⟩ := mem_Icc.mp ha
  have he : (2:ℝ) ≤ a := by exact_mod_cast ha'
  have hg : 1/2 ≤ log a := by linarith [log_le_log (by norm_num) he,log_two_gt_d9]
  have hp := log_le_log (by exact_mod_cast (show 0 < U by omega)) (Nat.cast_le.mpr hu)
  have hn := log_natCast_nonneg U
  have hd : 0 < log a := by linarith
  have hx : 0 < log X := by linarith
  have hq : log U / log a ≤ 2*log X := (div_le_iff₀ hd).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left hg hx.le])
  unfold coeff
  exact abs_le.mpr ⟨by linarith,by linarith [div_nonneg hn hd.le]⟩

theorem exchange (X Y Z R D U p : ℕ) :
    log p * (∑ m ∈ Ioc (lower Y Z R p) (upper X R p), slope p m * highPart (X-p*m) D * rest U m) =
      ∑ a ∈ Icc 2 U, coeff U a * raw X Y R Z D p a := by
  simp only [rest,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have hpos : 0 < a := by linarith [(mem_Icc.mp ha).1]
  let f (m : ℕ) := log p * (slope p m * highPart (X-p*m) D * (weight a * coeff U a))
  rw [show (∑ m ∈ Ioc (lower Y Z R p) (upper X R p),
      log p * (slope p m * highPart (X-p*m) D * (if a ∣ m then weight a * coeff U a else 0))) =
      ∑ m ∈ (Ioc (lower Y Z R p) (upper X R p)).filter (fun m => a ∣ m), f m by
        rw [sum_filter];simp [f,mul_ite],reindex hpos,raw,batch,mul_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold f
  rw [Nat.mul_assoc p a b];ring

theorem identity {U : ℕ} (hu : 1 ≤ U) (X Y Z R D : ℕ) :
    form X Y Z R D (approx U) =
      log U * (∑ p ∈ outer X Y Z, GcdOne.row X Y Z R D p) +
      ∑ p ∈ outer X Y Z, ∑ a ∈ Icc 2 U, coeff U a * raw X Y R Z D p a := by
  rw [form,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← exchange,GcdOne.row]
  simp only [split hu,mul_add,sum_add_distrib,← sum_mul]
  ring

end

#print axioms split
#print axioms size
#print axioms exchange
#print axioms identity
end GoldbachZfcReduction.GcdTruncate
