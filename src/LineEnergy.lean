import GcdApprox

set_option autoImplicit false
namespace GoldbachZfcReduction.LineEnergy
noncomputable section
open Finset Real Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def off (N : ℕ) (z : ℕ → ℝ) := ∑ j ∈ range N, ∑ i ∈ range j, z i * z j

theorem expand (N : ℕ) (z : ℕ → ℝ) :
    (∑ j ∈ range N, z j)^2 = (∑ j ∈ range N, z j ^ 2) + 2*off N z := by
  unfold off
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,sum_range_succ,← sum_mul,add_sq,ih]
    ring

def shift (N : ℕ) (z : ℕ → ℝ) (h : ℕ) :=
  ∑ i ∈ range (N-h), z i * z (i+h)

theorem shifts (N : ℕ) (z : ℕ → ℝ) :
    off N z = ∑ h ∈ Ioc 0 N, shift N z h := by
  unfold off shift
  rw [sum_sigma' _ _ (fun j i => z i * z j),sum_sigma' _ _ (fun h i => z i * z (i+h))]
  apply sum_bij (fun s _ => (⟨s.1-s.2,s.2⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨j,i⟩ hi
    simp only [mem_sigma,mem_range,mem_Ioc] at *
    omega
  · rintro ⟨j,i⟩ hi ⟨k,u⟩ hu he
    have h1 : j-i=k-u := congrArg Sigma.fst he
    have h2 : i=u := congrArg (fun s : Σ _ : ℕ, ℕ => s.2) he
    simp only [mem_sigma,mem_range] at hi hu
    exact Sigma.ext (show j=k by omega) (heq_of_eq h2)
  · rintro ⟨h,i⟩ hi
    simp only [mem_sigma,mem_range,mem_Ioc] at hi
    exact ⟨⟨i+h,i⟩,by simp only [mem_sigma,mem_range];omega,by simp⟩
  · rintro ⟨j,i⟩ hi
    simp only [mem_sigma,mem_range] at hi
    change z i * z j = z i * z (i+(j-i))
    rw [Nat.add_sub_of_le hi.2.le]

theorem single (N : ℕ) (z : ℕ → ℝ) (h : ℕ) :
    |shift N z h| ≤ ∑ j ∈ range N, z j ^ 2 := by
  have h1 : ∑ i ∈ range (N-h), z i ^ 2 ≤ ∑ j ∈ range N, z j ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) fun _ _ _ => sq_nonneg _
  have h2 : ∑ i ∈ range (N-h), z (i+h) ^ 2 ≤ ∑ j ∈ range N, z j ^ 2 := by
    have hinj : Function.Injective (fun i : ℕ => i+h) := fun _ _ he => Nat.add_right_cancel he
    rw [← sum_image (f:=fun i => z i ^ 2) (s:=range (N-h)) hinj.injOn]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [mem_range] at hi ⊢
    omega
  have hh : 2*|shift N z h| ≤ ∑ i ∈ range (N-h), (z i^2 + z (i+h)^2) := by
    unfold shift
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    nlinarith [sq_nonneg (|z i| - |z (i+h)|),sq_abs (z i),sq_abs (z (i+h))]
  rw [sum_add_distrib] at hh
  linarith

theorem weighted {ι : Type} (s : Finset ι) (w f : ι → ℝ) (hp : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, f i)^2 ≤ (∑ i ∈ s, (w i)⁻¹) * ∑ i ∈ s, w i * (f i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => (√(w i))⁻¹) (fun i => √(w i)*f i)
  have he : (∑ i ∈ s, (√(w i))⁻¹*(√(w i)*f i)) = ∑ i ∈ s, f i :=
    sum_congr rfl fun i hi => inv_mul_cancel_left₀ (sqrt_pos.mpr (hp i hi)).ne' _
  rw [he] at h
  convert h using 2
  · exact sum_congr rfl fun i hi => by rw [inv_pow,sq_sqrt (hp i hi).le]
  · exact sum_congr rfl fun i hi => by rw [mul_pow,sq_sqrt (hp i hi).le]

def distant (N : ℕ) (z : ℕ → ℝ) (J : ℕ) :=
  ∑ h ∈ Ioc J N, shift N z h

theorem discard (N : ℕ) (z : ℕ → ℝ) (J : ℕ) :
    |(∑ j ∈ range N, z j)^2 - 2*distant N z J| ≤
      (1+2*J) * ∑ j ∈ range N, z j ^ 2 := by
  let F := fun h => shift N z h
  have hh : (∑ h ∈ Ioc 0 N, F h) = (∑ h ∈ Ioc 0 (min J N), F h) + distant N z J := by
    rcases le_total J N with h|h
    · have hu : Ioc 0 N = Ioc 0 J ∪ Ioc J N := by
        ext i
        simp only [mem_Ioc,mem_union]
        omega
      have hd : Disjoint (Ioc 0 J) (Ioc J N) := by
        exact disjoint_left.mpr fun _ hi hj => (not_lt_of_ge (mem_Ioc.mp hi).2) (mem_Ioc.mp hj).1
      rw [min_eq_left h,hu,sum_union hd]
      rfl
    · rw [min_eq_right h,distant,Ioc_eq_empty_of_le h,sum_empty,add_zero]
  have hs : 0 ≤ ∑ i ∈ range N, z i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb : |∑ h ∈ Ioc 0 (min J N), F h| ≤ J * ∑ i ∈ range N, z i^2 := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum fun h _ => single N z h).trans
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left ..)) hs
  rw [expand,shifts,hh,mul_add,← add_assoc,add_sub_cancel_right,add_mul,one_mul,mul_assoc]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg hs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num))

end

#print axioms expand
#print axioms shifts
#print axioms single
#print axioms weighted
#print axioms discard
end GoldbachZfcReduction.LineEnergy
