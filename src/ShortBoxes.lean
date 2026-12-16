import ShortProjection

set_option autoImplicit false
namespace GoldbachZfcReduction.ShortBoxes
noncomputable section
open Finset ShortProjection

/-- A window with right endpoint j. The upper endpoint of the index condition
is strict, so each integer m occurs exactly H times. -/
def box (s : Finset ℕ) (H j : ℕ) := s.filter fun m => m ≤ j ∧ j < m+H

def piece (s : Finset ℕ) (X H : ℕ) (b c : ℕ → ℝ) (j n : ℕ) :=
  row (box s H j) (Icc X (X+H)) b c n

def output (u s : Finset ℕ) (a b : ℕ → ℝ) (k : ℕ) :=
  ∑ n ∈ u, a n * ∑ m ∈ s, if k=n+m then b m else 0

theorem duality (u s t : Finset ℕ) (a b c : ℕ → ℝ) :
    (∑ k ∈ t, output u s a b k * c k) = ∑ n ∈ u, a n * row s t b c n := by
  simp only [output,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [mul_assoc,sum_mul,← mul_sum]
  congr 1
  rw [sum_comm]
  unfold row
  refine sum_congr rfl fun m _ => ?_
  simp [ite_mul,sum_ite_eq',mul_ite]

theorem cover {s : Finset ℕ} {M : ℕ} (hs : ∀ m ∈ s, m ≤ M) (X H : ℕ) (b c : ℕ → ℝ)
    (n : ℕ) :
    (∑ j ∈ range (M+H), piece s X H b c j n) =
      H * row s (Icc X (X+H)) b c n := by
  simp only [piece,row,box,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_filter]
  have hw : (range (M+H)).filter (fun j => m ≤ j ∧ j < m+H) = Ico m (m+H) := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico]
    have := hs m hm
    omega
  rw [hw,sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul]

theorem off {n j X H : ℕ} (s : Finset ℕ) (b c : ℕ → ℝ)
    (hj : j+n ∉ Ico X (X+2*H)) : piece s X H b c j n = 0 := by
  unfold piece row
  refine sum_eq_zero fun m hm => ?_
  have := (mem_filter.mp hm).2
  rw [if_neg (show n+m ∉ Icc X (X+H) by
    rw [mem_Ico] at hj
    rw [mem_Icc]
    omega),mul_zero]

theorem local_bound (s : Finset ℕ) (M X H : ℕ) (b c : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range (M+H), piece s X H b c j n)^2 ≤
      2*H * ∑ j ∈ range (M+H), (piece s X H b c j n)^2 := by
  let d := fun j => piece s X H b c j n
  let J := (range (M+H)).filter fun j => j+n ∈ Ico X (X+2*H)
  have hJ : J ⊆ range (M+H) := filter_subset _ _
  have hc : J.card ≤ 2*H := by
    have hh : J.card ≤ (Ico X (X+2*H)).card :=
      card_le_card_of_injOn (fun j => j+n) (fun j hj => (mem_filter.mp hj).2)
        (fun j _ k _ h => Nat.add_right_cancel h)
    simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using hh
  have he : (∑ j ∈ J, d j) = ∑ j ∈ range (M+H), d j := by
    refine sum_subset hJ fun j hj h => off s b c (fun hz => h (mem_filter.mpr ⟨hj,hz⟩))
  have hu := sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) d
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,he] at hu
  refine hu.trans (mul_le_mul ?_ (sum_le_sum_of_subset_of_nonneg hJ
    (fun j _ _ => sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  exact_mod_cast hc

theorem overlap {s : Finset ℕ} {M : ℕ} (hs : ∀ m ∈ s, m ≤ M) (u : Finset ℕ)
    (X H : ℕ) (b c : ℕ → ℝ) :
    (H:ℝ)^2 * (∑ n ∈ u, (row s (Icc X (X+H)) b c n)^2) ≤
      2*H * ∑ j ∈ range (M+H), ∑ n ∈ u, (piece s X H b c j n)^2 := by
  rw [sum_comm (s:=range (M+H)),mul_sum,mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [← mul_pow,← cover hs]
  exact local_bound s M X H b c n

end

#print axioms duality
#print axioms cover
#print axioms off
#print axioms local_bound
#print axioms overlap
end GoldbachZfcReduction.ShortBoxes
