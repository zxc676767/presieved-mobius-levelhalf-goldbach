import SplitMass

set_option autoImplicit false
namespace GoldbachZfcReduction.SplitWeights
noncomputable section
open Filter Finset Real PowerDensities PowerLengths UniformTransfer SquareScales
open RoughThin RoughTail CollarPower
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical

def prime (X m : ℕ) : ℝ := if good X m then log m else 0

def bilinear (X Y D : ℕ) (a b : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :=
  ∑ p ∈ Ioc Y X, ∑ m ∈ Ioc Y (stop X p),
    highPart (X-p*m) D * f p m * (a p*b m)

def primeForm (X Y D : ℕ) := bilinear X Y D (prime X) (prime X)
def full (X Y D : ℕ) := bilinear X Y D (fun p => vonMangoldt p) (fun m => vonMangoldt m)

variable {X Y D : ℕ}

theorem interval (p X Y : ℕ) (hp : p ∈ Ioc Y X) :
    Ioc Y (stop X p) = (Ioc Y X).filter fun m => p*m ≤ X-2 := by
  ext m
  have h : 0 < p := by have := (mem_Ioc.mp hp).1; omega
  have hu : stop X p ≤ X := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  rw [mem_filter,mem_Ioc,mem_Ioc,mul_comm,← Nat.le_div_iff_mul_le h]
  change _ ↔ _ ∧ m ≤ stop X p
  omega

theorem transpose (X Y : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ Ioc Y X, ∑ m ∈ Ioc Y (stop X p), f p m) =
    ∑ p ∈ Ioc Y X, ∑ m ∈ Ioc Y (stop X p), f m p := by
  have hh (g : ℕ → ℕ → ℝ) :
      (∑ p ∈ Ioc Y X, ∑ m ∈ Ioc Y (stop X p), g p m) =
      ∑ p ∈ Ioc Y X, ∑ m ∈ Ioc Y X, if p*m ≤ X-2 then g p m else 0 := by
    refine sum_congr rfl fun p hp => ?_
    rw [interval p X Y hp,sum_filter]
  rw [hh,hh,sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun m _ => ?_
  rw [mul_comm m p]

theorem delta {m : ℕ} (hx : 0 < X) :
    |(vonMangoldt m:ℝ) - prime X m| ≤ removed X m := by
  unfold prime
  split
  · rename_i h
    rw [vonMangoldt_apply_prime h.1,sub_self,abs_zero]
    exact removed_pos ..
  rename_i h
  rw [sub_zero,abs_of_nonneg vonMangoldt_nonneg]
  exact strip hx h

theorem tensor {p m : ℕ} (hx : 0 < X) (hp : p ∈ Ioc Y X) (hm : m ∈ Ioc Y (stop X p)) :
    |(vonMangoldt p:ℝ)*vonMangoldt m - prime X p*prime X m| ≤
      log X*(removed X p + removed X m) := by
  have hl := log_natCast_nonneg X
  have hm' := (mem_filter.mp ((interval p X Y hp) ▸ hm : m ∈ (Ioc Y X).filter fun m => p*m ≤ X-2)).1
  have hu : |(vonMangoldt m:ℝ)| ≤ log X := by
    rw [abs_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log.trans (log_le_log
      (by exact_mod_cast (show 0 < m by have := (mem_Ioc.mp hm').1; omega))
      (by exact_mod_cast (mem_Ioc.mp hm').2))
  have hv : |prime X p| ≤ log X := by
    unfold prime
    split
    · rename_i hg
      rw [abs_of_nonneg (log_natCast_nonneg _)]
      exact log_le_log (by exact_mod_cast hg.1.pos) (by exact_mod_cast (mem_Ioc.mp hp).2)
    rw [abs_zero]; exact hl
  rw [show (vonMangoldt p:ℝ)*vonMangoldt m - prime X p*prime X m =
      (vonMangoldt p-prime X p)*vonMangoldt m + prime X p*(vonMangoldt m-prime X m) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,mul_add,mul_comm (log X) (removed X p)]
  exact add_le_add (mul_le_mul (delta hx) hu (abs_nonneg _) (removed_pos ..))
    (mul_le_mul hv (delta hx) (abs_nonneg _) hl)

end

#print axioms interval
#print axioms transpose
#print axioms delta
#print axioms tensor
end GoldbachZfcReduction.SplitWeights
