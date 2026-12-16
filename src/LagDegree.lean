import LineKernel

set_option autoImplicit false
namespace GoldbachZfcReduction.LagDegree
noncomputable section
open Finset Real Filter DivisorTail
open scoped Classical

def light (N G d m h : ℕ) : Prop :=
  N < h*G ∧ d.gcd h ≤ G ∧ m.gcd h ≤ G

def penalty (P : Prop) : ℝ := if P then 0 else 1

theorem positive (P : Prop) : 0 ≤ penalty P := by unfold penalty; split <;> norm_num

theorem multiples (N G g : ℕ) :
    (G:ℝ) * ∑ h ∈ Ioc 0 N, (if G < g ∧ g ∣ h then (1:ℝ) else 0) ≤ N := by
  by_cases he : G < g
  · have hg : 0 < g := by omega
    have hs : (Ioc 0 N).filter (fun h => G < g ∧ g ∣ h) ⊆
        (Ioc 0 (N/g)).image (fun j => j*g) := by
      intro h hh
      obtain ⟨hm,_,hd⟩ := mem_filter.mp hh
      have hx := Nat.div_mul_cancel hd
      refine mem_image.mpr ⟨h/g,mem_Ioc.mpr ⟨?_,Nat.div_le_div_right (mem_Ioc.mp hm).2⟩,hx⟩
      by_contra! ht
      rw [Nat.eq_zero_of_le_zero ht,zero_mul] at hx
      exact (mem_Ioc.mp hm).1.ne hx
    have hc := (card_le_card hs).trans card_image_le
    rw [Nat.card_Ioc,Nat.sub_zero] at hc
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (Nat.mul_le_mul he.le hc).trans (Nat.mul_div_le N g)
  · simp [he]

theorem common (N G : ℕ) {d : ℕ} (hd : 0 < d) :
    (G:ℝ) * ∑ h ∈ Ioc 0 N, penalty (d.gcd h ≤ G) ≤ N * tau d := by
  apply le_trans (b:=(G:ℝ) * ∑ h ∈ Ioc 0 N, ∑ g ∈ d.divisors,
    if G < g ∧ g ∣ h then (1:ℝ) else 0)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum fun h _ => ?_
    have hn (g : ℕ) : 0 ≤ (if G < g ∧ g ∣ h then (1:ℝ) else 0) := by split <;> norm_num
    unfold penalty
    split
    · exact sum_nonneg fun g _ => hn g
    · rename_i hgt
      have hm := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d h,hd.ne'⟩
      apply le_trans _ (single_le_sum (f:=fun g => if G < g ∧ g ∣ h then (1:ℝ) else 0)
        (fun g _ => hn g) hm)
      dsimp only
      rw [if_pos (show G < d.gcd h ∧ d.gcd h ∣ h from ⟨lt_of_not_ge hgt,Nat.gcd_dvd_right d h⟩)]
  rw [sum_comm,mul_sum]
  apply (sum_le_sum fun g _ => multiples N G g).trans
  rw [sum_const,nsmul_eq_mul,tau,mul_comm]

theorem short (N G : ℕ) :
    (G:ℝ) * ∑ h ∈ Ioc 0 N, penalty (N < h*G) ≤ N := by
  by_cases hg : G=0
  · simp [hg]
  have hs : (Ioc 0 N).filter (fun h => ¬ N < h*G) ⊆ Ioc 0 (N/G) := by
    intro h hh
    obtain ⟨hi,hh⟩ := mem_filter.mp hh
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,(Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hg)).mpr
      (le_of_not_gt hh)⟩
  have hc := card_le_card hs
  rw [Nat.card_Ioc,Nat.sub_zero] at hc
  have he (h : ℕ) : penalty (N < h*G) = if ¬ N < h*G then (1:ℝ) else 0 := by
    by_cases ha : N < h*G <;> simp [penalty,ha]
  simp only [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (Nat.mul_le_mul_left G hc).trans (Nat.mul_div_le N G)

theorem density (N G : ℕ) {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    (G:ℝ) * ∑ h ∈ Ioc 0 N, penalty (light N G d m h) ≤ N * (1+tau d+tau m) := by
  have h (h : ℕ) : penalty (light N G d m h) ≤
      penalty (N < h*G) + penalty (d.gcd h ≤ G) + penalty (m.gcd h ≤ G) := by
    by_cases a : N < h*G <;> by_cases b : d.gcd h ≤ G <;> by_cases c : m.gcd h ≤ G <;>
      norm_num [light,penalty,a,b,c]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => h j) (Nat.cast_nonneg _)).trans
  rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add,mul_add,mul_add,mul_one]
  exact add_le_add (add_le_add (short N G) (common N G hd)) (common N G hm)

end

#print axioms positive
#print axioms multiples
#print axioms common
#print axioms short
#print axioms density
end GoldbachZfcReduction.LagDegree
