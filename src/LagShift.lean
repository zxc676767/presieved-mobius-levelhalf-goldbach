import LagDegree
import LineEnergy

set_option autoImplicit false
namespace GoldbachZfcReduction.LagShift
noncomputable section
open Finset Real Filter LineEnergy LagDegree LineFlip LineSequence
open scoped Classical

def slice (N : ℕ) (z : ℕ → ℝ) (P : ℕ → ℕ → Prop) (h : ℕ) :=
  ∑ i ∈ range (N-h), if P h i then z i * z (i+h) else 0

def kept (N J : ℕ) (z : ℕ → ℝ) (P : ℕ → ℕ → Prop) :=
  ∑ h ∈ Ioc J N, slice N z P h

variable {N J G : ℕ} {z : ℕ → ℝ} {P : ℕ → ℕ → Prop}

theorem endpoint (h : ℕ) (he : ∀ i < N-h, P h i ↔ P h (i+h)) (z : ℕ → ℝ) :
    |shift N z h - slice N z P h| ≤ ∑ i ∈ range N, penalty (P h i) * z i ^ 2 := by
  let w := fun i => penalty (P h i) * z i ^ 2
  have hw (i) : 0 ≤ w i := mul_nonneg (positive _) (sq_nonneg _)
  have h1 : ∑ i ∈ range (N-h), w i ≤ ∑ i ∈ range N, w i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (fun i _ _ => hw i)
  have h2 : ∑ i ∈ range (N-h), w (i+h) ≤ ∑ i ∈ range N, w i := by
    have hinj : Function.Injective (fun i : ℕ => i+h) := fun _ _ he => Nat.add_right_cancel he
    rw [← sum_image (f:=w) (s:=range (N-h)) hinj.injOn]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hw i)
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [mem_range] at hi ⊢
    omega
  unfold shift slice
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ i ∈ range (N-h), (w i + w (i+h))/2)
  · refine sum_le_sum fun i hi => ?_
    dsimp only [w]
    rw [← propext (he i (mem_range.mp hi))]
    by_cases hh : P h i
    · simp [hh,penalty]
    simp only [if_neg hh,sub_zero,penalty,one_mul]
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (z i + z (i+h)),sq_nonneg (z i - z (i+h))]
  rw [← sum_div,sum_add_distrib]
  change _ ≤ ∑ i ∈ range N, w i
  linarith only [h1,h2]

theorem compare (J G : ℕ) (he : ∀ h, ∀ i < N-h, P h i ↔ P h (i+h)) (z : ℕ → ℝ) :
    (G:ℝ) * |distant N z J - kept N J z P| ≤
      ∑ i ∈ range N, (G * ∑ h ∈ Ioc 0 N, penalty (P h i)) * z i ^ 2 := by
  unfold distant kept
  rw [← sum_sub_distrib]
  have hs : Ioc J N ⊆ Ioc 0 N := fun h hh => mem_Ioc.mpr
    ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hh).1,(mem_Ioc.mp hh).2⟩
  apply le_trans (b:=(G:ℝ) * ∑ h ∈ Ioc 0 N, ∑ i ∈ range N, penalty (P h i) * z i ^ 2)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => endpoint h (he h) z)).trans
      (sum_le_sum_of_subset_of_nonneg hs fun h _ _ =>
        sum_nonneg fun i _ => mul_nonneg (positive _) (sq_nonneg _))
  rw [sum_comm,mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_mul,mul_assoc]

theorem stable {X Y Z R D : ℕ} {r : ℕ × ℕ} (hr : r ∈ rows X Y Z D)
    (G h i : ℕ) (hi : i < size X Y Z R D r - h) :
    let d := nextD X Y Z R D r
    let m := nextM X Y Z R D r
    let N := size X Y Z R D r
    light N G (d i) (m i) h ↔ light N G (d (i+h)) (m (i+h)) h := by
  obtain ⟨hd,hm⟩ := LineSequence.step hr (Nat.le_add_right i h)
    (show i+h < size X Y Z R D r by omega)
  rw [Nat.add_sub_cancel_left] at hd hm
  dsimp only [light]
  rw [hd,hm,Nat.gcd_add_mul_right_left,Nat.gcd_add_mul_right_left]

end

#print axioms endpoint
#print axioms compare
#print axioms stable
end GoldbachZfcReduction.LagShift
