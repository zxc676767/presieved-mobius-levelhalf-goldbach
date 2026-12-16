import KernelSupport

/- Sum over a box containing one valid decomposition for each index.
   No coprimality or uniqueness of the remaining two indices is needed. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.KernelMass
noncomputable section
open Finset CoprimeKernel KernelSupport

def box (m u : ℕ) := exceptional m ×ˢ (Icc 1 u ×ˢ Icc 1 u)
def index (z : ℕ × ℕ × ℕ) := z.2.1^2*z.1*z.2.2
def cost (z : ℕ × ℕ × ℕ) : ℝ := (z.2.1:ℝ)⁻¹*(z.2.2:ℝ)⁻¹
def mass (m n : ℕ) := |H m n| * Real.sqrt (n:ℝ) / (n:ℝ)

theorem cover {m u n : ℕ} (hm : 0 < m) (hn : n ∈ Icc 1 u) :
    ∃ z ∈ box m u, index z = n ∧ mass m n ≤ cost z := by
  obtain ⟨hn1,hnu⟩ := mem_Icc.mp hn
  obtain ⟨a,b,ha,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn1
  let k := shared m a
  have hk : 0 < k := Nat.pos_of_dvd_of_pos (divides m a) ha
  obtain ⟨j,hj⟩ := divides m a
  change a = k*j at hj
  have hp : 0 < j := by
    by_contra! hc
    rw [show j = 0 by omega,mul_zero] at hj
    omega
  have hbn : b ∣ n := by
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_pow_self b (by decide : 2 ≠ 0)) a
  have hjn : j ∣ n := by rw [← he,hj]; exact dvd_mul_of_dvd_right (dvd_mul_left j k) _
  have hv : b^2*k*j = n := by rw [mul_assoc,← hj,he]
  refine ⟨(k,b,j),mem_product.mpr ⟨shared_mem hm a,mem_product.mpr
    ⟨mem_Icc.mpr ⟨hb,(Nat.le_of_dvd hn1 hbn).trans hnu⟩,
     mem_Icc.mpr ⟨hp,(Nat.le_of_dvd hn1 hjn).trans hnu⟩⟩⟩,hv,?_⟩
  have ht := point hs hb m
  rw [he] at ht
  refine (div_le_div_of_nonneg_right ht (Nat.cast_nonneg n)).trans ?_
  change (b:ℝ)*k/n ≤ (b:ℝ)⁻¹*(j:ℝ)⁻¹
  rw [← hv,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  rw [← mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_of_eq (by ring)

theorem box_sum (m u : ℕ) :
    (∑ z ∈ box m u, cost z) =
      ((exceptional m).card:ℝ)*(∑ j ∈ Icc 1 u, (j:ℝ)⁻¹)^2 := by
  simp only [box,cost,sum_product,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul,sq]
  ring

theorem harmonic_le {u X : ℕ} (hu : u ≤ X) :
    (∑ j ∈ Icc 1 u, (j:ℝ)⁻¹) ≤ 1 + Real.log X := by
  refine le_trans ?_ (DivisorTail.harmonic X)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hu) fun _ _ _ => by positivity

theorem weighted {m u X : ℕ} (hm : 0 < m) (hu : u ≤ X) :
    (∑ n ∈ Icc 1 u, mass m n) ≤ ((exceptional m).card:ℝ)*(1 + Real.log X)^2 := by
  calc
    _ ≤ ∑ n ∈ Icc 1 u, ∑ z ∈ box m u, if index z = n then cost z else 0 := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨z,hz,he,hc⟩ := cover hm hn
      have ht := single_le_sum (f:=fun y => if index y = n then cost y else 0)
        (fun y (_ : y ∈ box m u) => by dsimp [cost]; split <;> positivity) hz
      exact le_trans (by simpa only [if_pos he] using hc : mass m n ≤
        if index z = n then cost z else 0) ht
    _ ≤ ∑ z ∈ box m u, cost z := by
      rw [sum_comm]
      refine sum_le_sum fun z _ => ?_
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · unfold cost; positivity
    _ ≤ _ := by
      rw [box_sum]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (harmonic_le hu) 2)
        (Nat.cast_nonneg _)

end

#print axioms cover
#print axioms box_sum
#print axioms harmonic_le
#print axioms weighted
end GoldbachZfcReduction.KernelMass
