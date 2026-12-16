import LineSequence
import LineCounts

set_option autoImplicit false
namespace GoldbachZfcReduction.LineMoment
noncomputable section
open Finset Real Filter LineFlip LineWindow LineSequence LineCounts ReverseRange DivisorTail GcdTruncate
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def wt (r : ℕ × ℕ) : ℝ := ↑(r.1*r.2)
def err (K m : ℕ) := (vonMangoldt m:ℝ) - approx K m

variable {X Y Z R D K j : ℕ} {r : ℕ × ℕ}

theorem wt_pos (hr : r ∈ rows X Y Z D) : 0 < wt r := by
  unfold wt
  exact_mod_cast Nat.mul_pos (prime (data hr).1).1.pos (mem_Icc.mp (data hr).2.1).1

theorem counting (hr : r ∈ rows X Y Z D) (R K : ℕ) :
    (∑ j ∈ range (size X Y Z R D r), LineCounts.count K (nextM X Y Z R D r j)) ≤
      size X Y Z R D r * (tau r.2 * (1+log K)) + K := by
  let N := LineSequence.size X Y Z R D r
  let M := nextM X Y Z R D r 0 + r.2
  have hb : 0 < r.2 := (mem_Icc.mp (data hr).2.1).1
  have he (j : ℕ) (hj : j < N) :
      nextM X Y Z R D r j + r.2*(j+1) = M := by
    have h := (LineSequence.step hr (Nat.zero_le j) hj).2
    simp only [Nat.sub_zero] at h
    rw [Nat.mul_succ,← add_assoc,← h]
  have hn : r.2*N < M := by
    by_cases h : N=0
    · rw [h,mul_zero]
      unfold M;omega
    have hi : N-1 < N := by omega
    have ht := he _ hi
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at ht
    have hv := (mem_Ioc.mp (spec hr hi).2.1).1
    omega
  apply le_trans _ (progression hb hn K)
  apply le_of_eq
  apply sum_bij (fun i _ => i+1)
  · intro i hi
    exact mem_Ioc.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩
  · exact fun _ _ _ _ h => Nat.add_right_cancel h
  · intro j hj
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hj
    exact ⟨j-1,mem_range.mpr (show j-1 < N by omega),by omega⟩
  · intro i hi
    rw [← he _ (mem_range.mp hi),Nat.add_sub_cancel]

theorem entry (hr : r ∈ rows X Y Z D) (hj : j < size X Y Z R D r)
    (hk : K ≤ X) :
    |term X Y Z R D (err K) r j| ≤
      2*(log X)^2*(1+LineCounts.count K (nextM X Y Z R D r j)) := by
  obtain ⟨hd,hm,he⟩ := spec hr hj
  obtain ⟨hp,hb,_⟩ := data hr
  have hj' := (mem_Ioc.mp hm).1
  have hd' : nextD X Y Z R D r j ≤ X :=
    (Nat.le_mul_of_pos_left _ (mem_Icc.mp hb).1).trans (by omega : r.2*nextD X Y Z R D r j ≤ X)
  have hm' : nextM X Y Z R D r j ≤ X :=
    (Nat.le_mul_of_pos_left _ (prime hp).1.pos).trans (by omega : r.1*nextM X Y Z R D r j ≤ X)
  have hL := log_natCast_nonneg X
  have hv : |err K (nextM X Y Z R D r j)| ≤ log X * (1+LineCounts.count K (nextM X Y Z R D r j)) := by
    rw [err,mul_add,mul_one]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg vonMangoldt_nonneg]
    exact add_le_add (ArithmeticFunction.vonMangoldt_le_log.trans
      (log_le_log (by exact_mod_cast (show 0 < nextM X Y Z R D r j by omega)) (Nat.cast_le.mpr hm')))
      (truncated hk _)
  have hu := ReverseVolume.item hp hm
  rw [term,amp,← mul_assoc,← mul_assoc,abs_mul,abs_mul,abs_of_nonneg (zero_le_one.trans hu.1)]
  apply (mul_le_mul (mul_le_mul hu.2 (BadModulus.weight_bound (by omega) hd')
    (abs_nonneg _) (by norm_num)) hv (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

theorem square (hr : r ∈ rows X Y Z D) (hj : j < size X Y Z R D r)
    (hk : 1 ≤ K) (hx : K ≤ X) :
    term X Y Z R D (err K) r j ^ 2 ≤
      8*K*(log X)^4*(1+LineCounts.count K (nextM X Y Z R D r j)) := by
  have h := entry hr hj hx
  have hc := basic K (nextM X Y Z R D r j)
  have ht : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hu := h.trans (mul_le_mul_of_nonneg_left
    (show 1+LineCounts.count K (nextM X Y Z R D r j) ≤ 2*K by linarith [hc.2]) (by positivity))
  rw [← sq_abs,sq]
  exact (mul_le_mul hu h (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))

end

#print axioms wt_pos
#print axioms counting
#print axioms entry
#print axioms square
end GoldbachZfcReduction.LineMoment
