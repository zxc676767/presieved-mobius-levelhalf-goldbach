import Paper7Balanced

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7PrimeRows
noncomputable section
open Filter Finset Paper7Cut WeightedPan ArithmeticFunction Paper7Balanced SquareScales

def active (X Y : ℕ) := (Ioc Y (dual X Y)).filter fun p => p.Prime ∧ ¬ p ∣ X

def mates (X Y p : ℕ) :=
  (Ioc Y ((X-2)/p)).filter fun m => m.Prime ∧ (X-p*m).Prime

def hits (X Y p : ℕ) := (Icc 1 (X-2)).filter fun n => p ∈ good X Y n

def weighted (X Y p : ℕ) :=
  ∑ m ∈ mates X Y p, Real.log ((X-p*m:ℕ):ℝ)*Real.log m

theorem move (X Y : ℕ) : main X Y =
    ∑ p ∈ active X Y, ∑ n ∈ hits X Y p, term X Y n p := by
  simp only [hits,sum_filter]
  rw [sum_comm (s:=active X Y)]
  apply sum_congr rfl
  intro n _
  rw [← sum_filter]
  have ht : (active X Y).filter (fun p => p ∈ good X Y n) = good X Y n := by
    ext p
    rw [mem_filter,and_iff_right_iff_imp]
    intro hp
    obtain ⟨hr,_,hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.1,hd⟩
  rw [ht]

variable {X Y p n m : ℕ}

theorem forward (hn : n ∈ hits X Y p) :
    (X-n)/p ∈ mates X Y p ∧ X-p*((X-n)/p) = n := by
  obtain ⟨hi,hg⟩ := mem_filter.mp hn
  obtain ⟨hr,hpr,_⟩ := mem_filter.mp hg
  obtain ⟨_,_,hd,hy,hq⟩ := mem_filter.mp hr
  have h2 := hpr.two_le
  have hu := (mem_Icc.mp hi).2
  have he : X-p*((X-n)/p) = n := by rw [Nat.mul_div_cancel' hd]; omega
  exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hy,Nat.div_le_div_right (by omega)⟩,hq,he.symm ▸ hpr⟩,he⟩

theorem backward (hp : p ∈ active X Y) (hm : m ∈ mates X Y p) :
    X-p*m ∈ hits X Y p ∧ (X-(X-p*m))/p = m := by
  obtain ⟨hi,hpr,hd⟩ := mem_filter.mp hp
  obtain ⟨hj,hq,hn⟩ := mem_filter.mp hm
  have hu : p*m ≤ X-2 := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hpr.pos).mp (mem_Ioc.mp hj).2
  have hl : 2 ≤ p*m := hpr.two_le.trans (Nat.le_mul_of_pos_right _ hq.pos)
  have he : X-(X-p*m) = p*m := by omega
  have hv : (X-(X-p*m))/p = m := by rw [he,Nat.mul_div_cancel_left _ hpr.pos]
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨?_,hn,hd⟩⟩,hv⟩
  exact mem_filter.mpr ⟨hi,hpr,he.symm ▸ dvd_mul_right p m,by rw [hv]; exact (mem_Ioc.mp hj).1,
    by rw [hv]; exact hq⟩

theorem row_eq (hp : p ∈ active X Y) :
    ∑ n ∈ hits X Y p, term X Y n p = weighted X Y p := by
  refine sum_bij' (fun n _ => (X-n)/p) (fun m _ => X-p*m)
    (fun _ h => (forward h).1) (fun _ h => (backward hp h).1)
    (fun _ h => (forward h).2) (fun _ h => (backward hp h).2) ?_
  intro n hn
  obtain ⟨hi,hg⟩ := mem_filter.mp hn
  obtain ⟨hr,hpr,_⟩ := mem_filter.mp hg
  have h2 : n ∈ Icc 2 (X-2) := mem_Icc.mpr ⟨hpr.two_le,(mem_Icc.mp hi).2⟩
  rw [(pair h2 hr).2.2.2.2.2,vonMangoldt_apply_prime hpr,(forward hn).2]

theorem row_le (hp : p ∈ active X Y) :
    weighted X Y p ≤ (mates X Y p).card * (Real.log X)^2 := by
  rw [← row_eq hp]
  apply (sum_le_sum fun n hn => (estimate (mem_filter.mp hn).1
    (mem_filter.mp (mem_filter.mp hn).2).1).2).trans
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hc : (hits X Y p).card ≤ (mates X Y p).card :=
    card_le_card_of_injOn (fun n => (X-n)/p) (fun _ h => (forward h).1)
      (fun n hn u hu he => (forward hn).2.symm.trans ((congrArg (fun v => X-p*v) he).trans (forward hu).2))
  exact_mod_cast hc

theorem decompose {A : ℝ} (ha : 0 < A) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, let Y := ⌊cap X A⌋₊
    0 ≤ balanced X Y - ∑ p ∈ active X Y, weighted X Y p ∧
    balanced X Y - ∑ p ∈ active X Y, weighted X Y p ≤ 2*UniformTransfer.scale X C := by
  filter_upwards [negligible ha C] with X h
  let Y := ⌊cap X A⌋₊
  have he : main X Y = ∑ p ∈ active X Y, weighted X Y p :=
    (move X Y).trans (sum_congr rfl fun _ hp => row_eq hp)
  change 0 ≤ balanced X Y - main X Y ∧ balanced X Y - main X Y ≤ _ at h
  rw [he] at h
  exact h

theorem reduce {A : ℝ} (ha : 0 < A) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, let Y := ⌊cap X A⌋₊
    ∀ K : ℝ, (∀ p ∈ active X Y,
      (mates X Y p).card * (Real.log X)^2 ≤ K * Paper7Series.singular X * X / (p-1:ℝ)) →
    0 ≤ balanced X Y ∧ balanced X Y ≤
      2*UniformTransfer.scale X C + K * Paper7Series.singular X * X *
        ∑ p ∈ active X Y, (p-1:ℝ)⁻¹ := by
  filter_upwards [decompose ha C] with X h
  intro Y K hk
  refine ⟨nonneg X Y,?_⟩
  rw [mul_sum]
  have hh : ∑ p ∈ active X Y, weighted X Y p ≤
      ∑ p ∈ active X Y, K * Paper7Series.singular X * X * (p-1:ℝ)⁻¹ :=
    sum_le_sum fun p hp => (row_le hp).trans (by rw [← div_eq_mul_inv]; exact hk p hp)
  exact (sub_le_iff_le_add.mp h.2).trans (add_le_add_left hh _)

end

#print axioms move
#print axioms forward
#print axioms backward
#print axioms row_eq
#print axioms row_le
#print axioms decompose
#print axioms reduce
end GoldbachZfcReduction.Paper7PrimeRows
