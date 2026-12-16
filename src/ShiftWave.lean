import ShiftFibres
import RankMax

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftWave
noncomputable section
open Finset Real DualPairs ShiftFibres ShortBoxes ShortProjection RoughTail
open scoped Classical

def coeff (s : Finset Pair) (a : ℕ) := ∑ z ∈ fibre s a, log z.2
def atom (D : ℕ) (z : Pair) (X : ℕ) := log z.2 * highPart (X-index z) D
def wave (T D : ℕ) := F (Icc 1 T) (fun n => highPart n D)
def moving (T D : ℕ) (Y : ℕ → ℕ) := RankMax.tail (domain T) (atom D) Y

variable {T D X : ℕ} {s : Finset Pair}

theorem row (hX : X ≤ T) (a D : ℕ) :
    (∑ m ∈ Icc 1 T, if X=a+m then highPart m D else 0) = highPart (X-a) D := by
  by_cases h : a < X
  · rw [sum_eq_single_of_mem (X-a) (mem_Icc.mpr ⟨by omega,by omega⟩) (fun m _ hm =>
      if_neg (by omega : X ≠ a+m)),if_pos (by omega)]
  rw [RoughTail.zero (by omega : X-a ≤ D)]
  exact sum_eq_zero fun m hm => if_neg (by have := (mem_Icc.mp hm).1; omega)

theorem group (hs : s ⊆ domain T) (hX : X ≤ T) (D : ℕ) :
    ∑ z ∈ s, atom D z X =
      output (Icc 1 T) (Icc 1 T) (coeff s) (fun n => highPart n D) X := by
  have he : ∀ z ∈ s, index z ∈ Icc 1 T := fun z hz => (extent (hs hz)).1
  rw [← sum_fiberwise_of_maps_to he,output]
  refine sum_congr rfl fun a _ => ?_
  rw [row hX,coeff,sum_mul]
  exact sum_congr rfl fun z hz => by rw [atom,(mem_filter.mp hz).2]

theorem cost (hs : s ⊆ domain T) :
    ∑ a ∈ Icc 1 T, (coeff s a)^2 ≤ 2*(log T)^2*s.card := by
  have he : ∀ z ∈ s, index z ∈ Icc 1 T := fun z hz => (extent (hs hz)).1
  have hh := sum_fiberwise_of_maps_to he (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  rw [← hh,mul_sum]
  refine sum_le_sum fun a _ => ?_
  have hu : 0 ≤ coeff s a := sum_nonneg fun _ _ => log_natCast_nonneg _
  have hv : coeff s a ≤ (fibre s a).card*log T := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun z hz => ?_
    have hg := hs (mem_filter.mp hz).1
    exact log_le_log (by exact_mod_cast (mem_filter.mp hg).2.2.1.pos)
      (by exact_mod_cast second z hg)
  apply (pow_le_pow_left₀ hu hv 2).trans
  have hc : ((fibre s a).card:ℝ) ≤ 2 := by exact_mod_cast two hs a
  change _ ≤ 2*(log T)^2*(fibre s a).card
  linarith only [mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ (fibre s a).card*(log T)^2)]

theorem finite {K : ℝ} (hk : ∀ α ∈ Set.Icc (0:ℝ) 1, ‖wave T D α‖ ≤ K)
    (hs : s ⊆ domain T) :
    ∑ X ∈ Icc 1 T, (∑ z ∈ s, atom D z X)^2 ≤ (K^2*(2*(log T)^2))*s.card := by
  rw [sum_congr rfl (fun X hx => congrArg (fun x : ℝ => x^2)
      (group hs (mem_Icc.mp hx).2 D))]
  rw [mul_assoc]
  exact (ShortGlobal.finite _ _ _ _ _ hk).trans (mul_le_mul_of_nonneg_left (cost hs) (sq_nonneg _))

theorem maximal (ht : 1 ≤ T) (hl : 1 ≤ log T) {K : ℝ}
    (hk : ∀ α ∈ Set.Icc (0:ℝ) 1, ‖wave T D α‖ ≤ K) (Y : ℕ → ℕ) :
    ∑ X ∈ Icc 1 T, (moving T D Y X)^2 ≤ 64*K^2*T*(log T)^4 := by
  have hsub (z : Pair) (hz : z ∈ domain T) :
      0 ≤ min z.1 z.2 ∧ min z.1 z.2 < 0+2^(Nat.log 2 T+1) := by
    rw [zero_add]
    exact ⟨Nat.zero_le _,(extent hz).2.trans_lt (Nat.lt_pow_succ_log_self (by decide) _)⟩
  have hh := RankMax.maximal (Icc 1 T) (atom D) Y (by positivity : 0 ≤ K^2*(2*(log T)^2))
    _ _ _ hsub (fun _ hs => finite hk hs)
  apply hh.trans
  have hx := Nat.pow_log_le_self 2 (Nat.ne_of_gt ht)
  have hv := log_le_log (by positivity : (0:ℝ) < (2:ℝ) ^ (Nat.log 2 T))
    (show (2:ℝ) ^ (Nat.log 2 T) ≤ T by exact_mod_cast hx)
  rw [log_pow] at hv
  have hb : ((Nat.log 2 T+1:ℕ):ℝ)+1 ≤ 4*log T := by
    push_cast
    linarith [mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2)
      (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 T))]
  have hc : ((domain T).card:ℝ) ≤ T*2 := by exact_mod_cast ShiftFibres.size T
  have hh' := mul_le_mul (pow_le_pow_left₀ (by positivity) hb 2)
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ K^2*(2*(log T)^2)))
    (by positivity) (by positivity)
  exact hh'.trans (le_of_eq (by ring))

end

#print axioms row
#print axioms group
#print axioms cost
#print axioms finite
#print axioms maximal
end GoldbachZfcReduction.ShiftWave
