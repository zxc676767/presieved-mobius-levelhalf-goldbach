import ShortGlobal
import DualPairs

set_option autoImplicit false
namespace GoldbachZfcReduction.RankMax
noncomputable section
open Finset Real DualPairs
open scoped Classical

def tail (s : Finset Pair) (f : Pair → ℕ → ℝ) (Y : ℕ → ℕ) (X : ℕ) :=
  ∑ z ∈ s, if Y X < min z.1 z.2 then f z X else 0

theorem combine {t : Finset ℕ} {u v : ℕ → ℝ} {k B : ℝ} (hk : 0 < k)
    (hu : ∑ X ∈ t, (u X)^2 ≤ k^2*B) (hv : ∑ X ∈ t, (v X)^2 ≤ B) :
    ∑ X ∈ t, (u X+v X)^2 ≤ (k+1)^2*B := by
  apply le_of_mul_le_mul_left _ hk
  rw [mul_sum]
  have h (x y : ℝ) : k*(x+y)^2 ≤ (k+1)*x^2+k*(k+1)*y^2 := by
    linarith only [sq_nonneg (x-k*y)]
  apply (sum_le_sum (fun X _ => h (u X) (v X))).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ k+1),
    mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ k*(k+1))]

theorem maximal (t : Finset ℕ) (f : Pair → ℕ → ℝ) (Y : ℕ → ℕ) {B : ℝ} (hb : 0 ≤ B)
    (n l : ℕ) (s : Finset Pair) (hs : ∀ z ∈ s, l ≤ min z.1 z.2 ∧ min z.1 z.2 < l+2^n)
    (h : ∀ u ⊆ s, ∑ X ∈ t, (∑ z ∈ u, f z X)^2 ≤ B*u.card) :
    ∑ X ∈ t, (tail s f Y X)^2 ≤ ((n:ℝ)+1)^2 * (B*s.card) := by
  induction n generalizing l s with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_pow,one_mul]
    apply le_trans _ (h s (Subset.refl _))
    refine sum_le_sum fun X _ => ?_
    have he (z : Pair) (hz : z ∈ s) : min z.1 z.2 = l := by
      have hh := hs z hz
      rw [pow_zero] at hh
      omega
    unfold tail
    rw [sum_congr rfl (show ∀ z ∈ s, (if Y X < min z.1 z.2 then f z X else 0) =
      (if Y X < l then f z X else 0) from fun z hz => by rw [he z hz])]
    by_cases ht : Y X < l
    · simp [ht]
    simp [ht,sq_nonneg]
  | succ n ih =>
    let m := l + 2^n
    let p := fun z : Pair => min z.1 z.2 < m
    let a := s.filter p
    let b := s.filter fun z => ¬ p z
    have ha : a ⊆ s := filter_subset _ _
    have hc : b ⊆ s := filter_subset _ _
    have hcard : (a.card:ℝ) + b.card = s.card := by
      simpa only [sum_const,nsmul_eq_mul,mul_one] using
        sum_filter_add_sum_filter_not s p (fun _ => (1:ℝ))
    have h1 := ih l a (fun z hz => ⟨(hs z (ha hz)).1,(mem_filter.mp hz).2⟩)
      (fun u hu => h u (hu.trans ha))
    have h2 := ih m b (fun z hz => by
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      have hv := (hs z hz).2
      rw [pow_succ] at hv
      exact ⟨le_of_not_gt hz', by unfold m; omega⟩) (fun u hu => h u (hu.trans hc))
    let u := fun X => if Y X < m then tail a f Y X else tail b f Y X
    let v := fun X => if Y X < m then ∑ z ∈ b, f z X else 0
    have he (X : ℕ) : tail s f Y X = u X + v X := by
      rw [tail,← sum_filter_add_sum_filter_not s p]
      change tail a f Y X + tail b f Y X = _
      unfold u v
      split
      · rename_i hx
        congr 1
        refine sum_congr rfl fun z hz => if_pos (hx.trans_le ?_)
        exact le_of_not_gt (mem_filter.mp hz).2
      · rename_i hx
        have hz : tail a f Y X = 0 := sum_eq_zero fun z hz =>
          if_neg (not_lt.mpr ((le_of_lt (show min z.1 z.2 < m from (mem_filter.mp hz).2)).trans
            (le_of_not_gt hx)))
        rw [hz,zero_add,add_zero]
    simp_rw [he,Nat.cast_succ]
    apply combine (by positivity : (0:ℝ) < (n:ℝ)+1)
    · apply le_trans (b:=∑ X ∈ t, ((tail a f Y X)^2 + (tail b f Y X)^2))
      · exact sum_le_sum fun X _ => by unfold u; split <;> linarith only [sq_nonneg (tail a f Y X),sq_nonneg (tail b f Y X)]
      rw [sum_add_distrib,← hcard]
      linarith only [h1,h2]
    · apply le_trans _ ((h b hc).trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card hc)) hb))
      exact sum_le_sum fun X _ => by unfold v; split <;> simp [sq_nonneg]

end

#print axioms combine
#print axioms maximal
end GoldbachZfcReduction.RankMax
