import TriCut
import TriDiagonal

set_option autoImplicit false
namespace GoldbachZfcReduction.TriGram
noncomputable section
open Finset Real Filter LineFlip LineMoment TriRow TriCollapse TriFactor TriCut TriOrder
open scoped Classical

def vec (X D p b : ℕ) (f : Colour) (m : ℕ) : ℝ :=
  (atom X D p b m:ℝ) * (twist f p (X-p*m):ℝ)

def energy (X Y Z R D t : ℕ) (f : Colour) :=
  ∑ p ∈ primes X Y Z, ∑ b ∈ boxes X D p, wt (p,b) *
    (∑ m ∈ mates X Y Z R p t, vec X D p b f m)^2

theorem exchange {X Y Z p : ℕ} (hp : p ∈ primes X Y Z) (R D t : ℕ) (f : Colour) :
    (∑ b ∈ boxes X D p, wt (p,b) * lowerPairs (mates X Y Z R p t) (vec X D p b f)) =
    ∑ m ∈ mates X Y Z R p t, ∑ n ∈ mates X Y Z R p t,
      (↑(if n < m then (p:ℤ) * signed D (X-p*m) (X-p*n) *
        (twist f p (X-p*m) * twist f p (X-p*n)) else 0) : ℝ) := by
  simp only [lowerPairs,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  by_cases hh : n < m
  · simp only [if_pos hh,← collect hp hm hh,Int.cast_mul,Int.cast_natCast,Int.cast_sum,mul_sum,sum_mul]
    refine sum_congr rfl fun b _ => ?_
    simp only [vec,wt,Nat.cast_mul]
    ring
  simp [hh]

theorem diag {X Y Z p b D : ℕ} (hr : (p,b) ∈ rows X Y Z D) (R t : ℕ)
    {f : Colour} (hf : proper f) :
    (∑ i ∈ range (LineSequence.size X Y Z R D (p,b)),
      PairPrefix.truncated X Y Z R D t (p,b) i ^ 2) =
      ∑ m ∈ mates X Y Z R p t, vec X D p b f m ^ 2 := by
  have h := project hr R t (fun x => x^2) (by norm_num)
  apply h.trans
  refine sum_congr rfl fun m _ => ?_
  have hu : |(twist f p (X-p*m):ℝ)| = 1 := by exact_mod_cast size_twist hf p (X-p*m)
  rw [vec,mul_pow,← sq_abs (↑(twist f p (X-p*m)):ℝ),hu,one_pow,mul_one]

theorem square {f : Colour} (hf : proper f) (X Y Z R D t : ℕ) :
    energy X Y Z R D t f =
      TriFull.diagonal X Y Z R D (PairPrefix.truncated X Y Z R D t) +
        2 * (balance X Y Z R D t f : ℝ) := by
  rw [energy,TriFull.diagonal,TriSum.separate,TriCut.identity hf]
  simp only [Int.cast_sum]
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← exchange hp R D t f,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  have hr : (p,b) ∈ rows X Y Z D :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hp,(mem_filter.mp hb).1⟩,(mem_filter.mp hb).2⟩
  rw [decompose,diag hr R t hf,mul_add,mul_left_comm (wt (p,b)) 2]

theorem positive (X Y Z R D t : ℕ) (f : Colour) : 0 ≤ energy X Y Z R D t f := by
  refine sum_nonneg fun p hp => sum_nonneg fun b hb => mul_nonneg ?_ (sq_nonneg _)
  exact (wt_pos (show (p,b) ∈ rows X Y Z D from
    mem_filter.mpr ⟨mem_product.mpr ⟨hp,(mem_filter.mp hb).1⟩,(mem_filter.mp hb).2⟩)).le

end

#print axioms exchange
#print axioms diag
#print axioms square
#print axioms positive
end GoldbachZfcReduction.TriGram
