import VaughanDivisors

set_option autoImplicit false
namespace GoldbachZfcReduction.VaughanBands
noncomputable section
open Finset VaughanSieve VaughanBilinear VaughanIdentity VaughanTypeI VaughanReduction
open scoped Classical

def rows (X D : ℕ) := (Icc 1 X).filter fun m => D < m ∧ m*D ≤ X
def bands (X D : ℕ) := (rows X D).image (Nat.log 2)
def strip (X D j : ℕ) := (rows X D).filter fun m => Nat.log 2 m = j
def width (X j : ℕ) := min X (2 * 2^j)
def height (X j : ℕ) := X / 2^j

def piece (X D j : ℕ) (i : Index) :=
  maximal X (strip X D j) (Icc 1 (height X j)) (c (longMu D)) (c (longLambda D)) i

theorem count {X : ℕ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (D : ℕ) :
    ((bands X D).card:ℝ) ≤ 3*Real.log X := by
  have h : bands X D ⊆ range (Nat.log 2 X + 1) := by
    intro j hj
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right ((mem_Icc.mp (mem_filter.mp hm).1).2)))
  have he := card_le_card h
  rw [card_range] at he
  have hs := Nat.pow_log_le_self 2 (Nat.ne_of_gt hx)
  have hh := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ) ^ (Nat.log 2 X))
    (show (2:ℝ) ^ (Nat.log 2 X) ≤ X by exact_mod_cast hs)
  rw [Real.log_pow] at hh
  have hp : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hc : ((bands X D).card:ℝ) ≤ Nat.log 2 X + (1:ℝ) := by exact_mod_cast he
  linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X))]

theorem range_of_row {X D j m : ℕ} (h : m ∈ strip X D j) :
    1 ≤ m ∧ 2^j ≤ m ∧ m ≤ width X j := by
  obtain ⟨hm,rfl⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hm).1
  have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  rw [pow_succ,mul_comm] at hp
  exact ⟨hl,Nat.pow_log_le_self _ (by omega),le_min hu hp.le⟩

theorem dimensions {X D j : ℕ} (hj : j ∈ bands X D) :
    0 < width X j ∧ 0 < height X j ∧ width X j ≤ X ∧ height X j ≤ X ∧
    width X j * height X j ≤ 2*X ∧ width X j * D ≤ 2*X ∧ height X j * D ≤ 2*X := by
  obtain ⟨m,hm,he⟩ := mem_image.mp hj
  obtain ⟨h1,h2,h3⟩ := range_of_row (j:=j) (mem_filter.mpr ⟨hm,he⟩)
  obtain ⟨hu,hd⟩ := mem_filter.mp hm
  have hl := (mem_Icc.mp hu).2
  have hh : 2^j * height X j ≤ X := Nat.mul_div_le X _
  have hw : width X j ≤ 2 * 2^j := min_le_right _ _
  refine ⟨h1.trans h3,Nat.div_pos (h2.trans hl) (by positivity),min_le_left _ _,
    Nat.div_le_self _ _,?_,?_,?_⟩
  · exact (Nat.mul_le_mul_right _ hw).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hh)
  · refine (Nat.mul_le_mul_right D hw).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h2).trans hd.2)
  · have h : D ≤ 2*2^j := hd.1.le.trans (h3.trans hw)
    exact (Nat.mul_le_mul_left _ h).trans (by
      rw [mul_comm,mul_assoc]; exact Nat.mul_le_mul_left _ hh)

/-- Delete zero rows first, then group by the unique dyadic exponent. -/
theorem partition {X D y : ℕ} (hy : y ≤ X) (i : Index) :
    block (Icc 1 X) (Icc 1 X) (c (longMu D)) (c (longLambda D)) i y =
    ∑ j ∈ bands X D, block (strip X D j) (Icc 1 (height X j))
      (c (longMu D)) (c (longLambda D)) i y := by
  have he : block (Icc 1 X) (Icc 1 X) (c (longMu D)) (c (longLambda D)) i y =
      block (rows X D) (Icc 1 X) (c (longMu D)) (c (longLambda D)) i y := by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm he
    apply sum_eq_zero
    intro n _
    split
    · next h =>
      by_cases hd : m ≤ D
      · simp [c,long_support hd]
      have hn : n ≤ D := by
        by_contra! hn
        exact he (mem_filter.mpr ⟨hm,lt_of_not_ge hd,
          (Nat.mul_le_mul_left _ hn.le).trans (h.trans hy)⟩)
      simp [c,longLambda,high_apply,not_lt_of_ge hn]
    · rfl
  rw [he]
  have ha : ∀ m ∈ rows X D, Nat.log 2 m ∈ bands X D := fun m h => mem_image_of_mem _ h
  unfold block
  rw [← sum_fiberwise_of_maps_to ha]
  refine sum_congr rfl fun j hj => ?_
  refine sum_congr rfl fun m hm => ?_
  symm
  apply sum_subset (Icc_subset_Icc le_rfl (dimensions hj).2.2.2.1)
  intro n hn he
  apply if_neg
  intro h
  have hl := (range_of_row (X:=X) (D:=D) (j:=j) hm).2.1
  apply he
  refine mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(Nat.le_div_iff_mul_le (by positivity : 0 < 2^j)).mpr ?_⟩
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ hl).trans (h.trans hy)

theorem bound (X D : ℕ) (i : Index) :
    maximal X (Icc 1 X) (Icc 1 X) (c (longMu D)) (c (longLambda D)) i ≤
      ∑ j ∈ bands X D, piece X D j i := by
  apply sup'_le
  intro y hy
  rw [partition (Nat.le_of_lt_succ (mem_range.mp hy))]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  exact le_sup' (fun u => ‖block (strip X D j) (Icc 1 (height X j))
    (c (longMu D)) (c (longLambda D)) i u‖) hy

end

#print axioms count
#print axioms range_of_row
#print axioms dimensions
#print axioms partition
#print axioms bound
end GoldbachZfcReduction.VaughanBands
