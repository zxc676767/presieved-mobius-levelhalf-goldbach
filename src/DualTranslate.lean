import DualSwitch
import DualExceptions

set_option autoImplicit false
namespace GoldbachZfcReduction.DualTranslate
noncomputable section
open Filter Finset Real UniformTransfer SquareScales QuarterRange RoughTail
open DualSwitch DualExceptions

def entry (D p m X : ℕ) :=
    if ¬ p ∣ X ∧ ¬ m ∣ X then signed D (X-p*m) else 0

theorem translate (D a t : ℕ) :
    (∑ X ∈ Icc 1 t, signed D (X-a)) = mass D (t-a) := by
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos _),ih]
    by_cases h : a ≤ t
    · rw [show t+1-a=t-a+1 by omega]
      simp only [mass,sum_Icc_succ_top (Nat.succ_pos _)]
    · rw [show t+1-a=0 by omega,show t-a=0 by omega]
      simp [signed,RoughTail.zero (Nat.zero_le D)]

theorem exception (D p m X : ℕ) :
    |entry D p m X - signed D (X-p*m)| ≤
      (if p ∣ X then |highPart (X-p*m) D| else 0) +
      (if m ∣ X then |highPart (X-p*m) D| else 0) := by
  have hs : |signed D (X-p*m)| ≤ |highPart (X-p*m) D| := by
    rw [signed]
    split <;> simp
  rw [entry]
  split
  · rw [sub_self,abs_zero]
    split_ifs <;> positivity
  · rw [zero_sub,abs_neg]
    apply hs.trans
    rename_i h
    by_cases hp : p ∣ X
    · rw [if_pos hp]
      exact le_add_of_nonneg_right (by split <;> positivity)
    · have hm : m ∣ X := Classical.byContradiction fun hm => h ⟨hp,hm⟩
      simp [hp,hm]

theorem compare {T t : ℕ} (ht : t ≤ T) (D p m : ℕ) :
    |(∑ X ∈ Icc 1 t, entry D p m X) - mass D (t-p*m)| ≤
      loss T D (p*m) p + loss T D (p*m) m := by
  rw [← translate,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (fun X _ => exception D p m X))
  rw [sum_add_distrib,← sum_filter,← sum_filter]
  have hu : Icc 1 t ⊆ Icc 1 T := Icc_subset_Icc le_rfl ht
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hu)
    (fun _ _ _ => abs_nonneg _)) (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hu)
    (fun _ _ _ => abs_nonneg _))

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℕ in atTop, ∀ p m : ℕ, root T (1/4) ≤ p → root T (1/4) ≤ m →
      ∀ L U : ℕ, U ≤ T → |∑ X ∈ Ioc L U, entry (start T) p m X| ≤ K * scale T A := by
  obtain ⟨B,hb,hB⟩ := DualSwitch.uniform ha
  obtain ⟨C,hc,hC⟩ := DualExceptions.uniform ha
  refine ⟨2*(B+2*C),by positivity,?_⟩
  filter_upwards [hB,hC,absorb A] with T h he hx
  intro p m hp hm L U hu
  have hl : 0 < log T := by linarith [hx.2.1]
  by_cases ht : L ≤ U
  · have hv (t : ℕ) (hh : t ≤ T) :
        |∑ X ∈ Icc 1 t, entry (start T) p m X| ≤ (B+2*C) * scale T A := by
      have hf := (compare hh (start T) p m).trans
        (add_le_add (he p hp _ _) (he m hm _ _))
      have hg := h (t-p*m) ((Nat.sub_le _ _).trans hh)
      obtain ⟨a,b⟩ := abs_le.mp hf
      obtain ⟨c,d⟩ := abs_le.mp hg
      rw [abs_le]
      constructor <;> linarith only [a,b,c,d]
    have ht' : Icc 1 U = Icc 1 L ∪ Ioc L U := by ext X; simp only [mem_union,mem_Icc,mem_Ioc]; omega
    have hd : Disjoint (Icc 1 L) (Ioc L U) := by rw [disjoint_left]; simp; omega
    have hh := hv U hu
    rw [ht',sum_union hd] at hh
    obtain ⟨a,b⟩ := abs_le.mp hh
    obtain ⟨c,d⟩ := abs_le.mp (hv L (ht.trans hu))
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d]
  rw [Ioc_eq_empty_of_le (le_of_not_ge ht),sum_empty,abs_zero,scale]
  positivity

end

#print axioms translate
#print axioms exception
#print axioms compare
#print axioms uniform
end GoldbachZfcReduction.DualTranslate
