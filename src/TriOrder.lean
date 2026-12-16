import TriRow

set_option autoImplicit false
namespace GoldbachZfcReduction.TriOrder
noncomputable section
open Finset Real Filter TriRow LineEnergy LineFlip LineSequence
open scoped Classical

def lowerPairs (s : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ m ∈ s, ∑ n ∈ s, if n < m then f m * f n else 0

theorem decompose (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ s, f m)^2 = (∑ m ∈ s, (f m)^2) + 2*lowerPairs s f := by
  have hd : (∑ m ∈ s, (f m)^2) =
      ∑ m ∈ s, ∑ n ∈ s, if n = m then f m*f n else 0 := by
    refine sum_congr rfl fun m hm => ?_
    simp [hm,pow_two]
  have hs : lowerPairs s f = ∑ m ∈ s, ∑ n ∈ s, if m < n then f m*f n else 0 := by
    rw [lowerPairs,sum_comm]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    rw [mul_comm]
  rw [pow_two,sum_mul,hd,two_mul]
  conv_rhs => rhs; rhs;rw [hs]
  rw [lowerPairs,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> first | (exfalso;omega) | ring

theorem order {X Y Z D p b : ℕ} (hr : (p,b) ∈ rows X Y Z D) (R t : ℕ) :
    off (size X Y Z R D (p,b)) (PairPrefix.truncated X Y Z R D t (p,b)) =
      lowerPairs (mates X Y Z R p t) (fun m => (atom X D p b m:ℝ)) := by
  have h := expand (size X Y Z R D (p,b)) (PairPrefix.truncated X Y Z R D t (p,b))
  have h1 := project hr R t (fun x => x) rfl
  have h2 := project hr R t (fun x => x^2) (by norm_num)
  dsimp only at h1 h2
  rw [h1,h2,decompose] at h
  linarith only [h]

end

#print axioms decompose
#print axioms order
end GoldbachZfcReduction.TriOrder
