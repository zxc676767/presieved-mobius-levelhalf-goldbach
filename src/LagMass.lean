import LagIndex

set_option autoImplicit false
namespace GoldbachZfcReduction.LagMass
noncomputable section
open Finset Real Filter LineFlip LineSequence LineMoment DivisorTail LagMoment VaughanDivisors
open scoped Classical

def height (X n : ℕ) := max (tau n) (tau (X-n))

theorem positive {X n : ℕ} (hn : 0 < n) : 1 ≤ height X n :=
  (GcdSavings.tau_one hn).trans (le_max_left _ _)

theorem hp (X n : ℕ) : 0 ≤ height X n := (LagMoment.nonneg _).trans (le_max_left _ _)

theorem reflected (X : ℕ) : ∑ n ∈ Ioo 0 X, tau (X-n) ^ 5 ≤ X * H X ^ (32:ℕ) := by
  have hi : Set.InjOn (fun n => X-n) (Ioo 0 X : Finset ℕ) := by
    intro n hn m hm he
    have h1 := (mem_Ioo.mp hn).2
    have := (mem_Ioo.mp hm).2
    dsimp at he
    omega
  rw [← sum_image (f:=fun n => tau n ^ 5) hi]
  apply le_trans _ (LagMoment.power 5 X)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => pow_nonneg (LagMoment.nonneg _) _)
  intro m hm
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
  exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (mem_Ioo.mp hn).2,Nat.sub_le ..⟩

theorem total (X Y Z R D : ℕ) :
    ∑ r ∈ rows X Y Z D, ∑ i ∈ range (size X Y Z R D r),
      height X (r.1 * nextM X Y Z R D r i) ^ 3 ≤ 2*X*H X ^ (32:ℕ) := by
  apply (LagIndex.bound X Y Z R D (fun n => height X n ^ 3)
    (fun n => pow_nonneg (hp X n) _)).trans
  have h (n : ℕ) :
      tau n * tau (X-n) * height X n ^ 3 ≤ tau n ^ 5 + tau (X-n) ^ 5 := by
    have h1 := LagMoment.nonneg n
    have h2 := LagMoment.nonneg (X-n)
    have h3 := hp X n
    apply (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left (tau n) (tau (X-n)))
      (le_max_right _ _) h2 h3) (pow_nonneg h3 3)).trans
    change height X n * height X n * height X n ^ 3 ≤ _
    rw [show height X n * height X n * height X n ^ 3 = height X n ^ 5 by ring]
    unfold height
    rcases le_total (tau n) (tau (X-n)) with e|e
    · rw [max_eq_right e]; exact le_add_of_nonneg_left (pow_nonneg h1 _)
    · rw [max_eq_left e]; exact le_add_of_nonneg_right (pow_nonneg h2 _)
  apply (sum_le_sum fun n _ => h n).trans
  rw [sum_add_distrib]
  have hs : ∑ n ∈ Ioo 0 X, tau n ^ 5 ≤ X * H X ^ (32:ℕ) :=
    (sum_le_sum_of_subset_of_nonneg (show Ioo 0 X ⊆ Icc 1 X from fun n hn =>
      mem_Icc.mpr ⟨(mem_Ioo.mp hn).1,(mem_Ioo.mp hn).2.le⟩)
      fun n _ _ => pow_nonneg (LagMoment.nonneg n) 5).trans (LagMoment.power 5 X)
  exact (add_le_add hs (reflected X)).trans (by apply le_of_eq;ring)

theorem count_le (U : ℕ) {m : ℕ} (hm : 0 < m) :
    LineCounts.count U m ≤ tau m := by
  have hs : (Icc 1 U).filter (fun a => a ∣ m) ⊆ m.divisors := fun _ ha =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp ha).2,hm.ne'⟩
  rw [LineCounts.count,← sum_filter,sum_const,nsmul_eq_mul,mul_one,tau]
  exact_mod_cast card_le_card hs

theorem entry {X Y Z R D U i : ℕ} {r : ℕ × ℕ} (hr : r ∈ rows X Y Z D)
    (hi : i < size X Y Z R D r) (hu : U ≤ X) :
    term X Y Z R D (err U) r i ^ 2 ≤
      16*(log X)^4*height X (r.1 * nextM X Y Z R D r i)^2 := by
  have h1 := (LagIndex.info hr hi).1
  have hm := Nat.zero_lt_of_lt (mem_Ioc.mp (spec hr hi).2.1).1
  have h2 := (count_le U hm).trans ((LagMoment.mono (dvd_mul_left _ r.1) h1).trans
    (le_max_left _ (tau (X-r.1 * nextM X Y Z R D r i))))
  have hh := add_le_add (positive (X:=X) h1) h2
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) ((LineMoment.entry hr hi hu).trans
    (mul_le_mul_of_nonneg_left hh (by positivity))) 2).trans
  unfold height
  exact le_of_eq (by ring)

end

#print axioms positive
#print axioms hp
#print axioms reflected
#print axioms total
#print axioms count_le
#print axioms entry
end GoldbachZfcReduction.LagMass
