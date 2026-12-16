import Paper7Dual

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Balanced
noncomputable section
open Filter Finset Paper7Cut WeightedPan ArithmeticFunction PrimePowerBudget SquareScales

/-- Prime rows of the moving sum in the collar, with prime complementary divisor. -/
def rows (X Y n : ℕ) : Finset ℕ :=
  (Ioc Y (dual X Y)).filter fun p =>
    p.Prime ∧ p ∣ X-n ∧ Y < (X-n)/p ∧ ((X-n)/p).Prime

def term (X Y n p : ℕ) : ℝ := vonMangoldt n * cell (X-n) p Y

def good (X Y n : ℕ) : Finset ℕ :=
  (rows X Y n).filter fun p => n.Prime ∧ ¬ p ∣ X

def balanced (X Y : ℕ) := ∑ n ∈ Icc 1 (X-2), ∑ p ∈ rows X Y n, term X Y n p
def main (X Y : ℕ) := ∑ n ∈ Icc 1 (X-2), ∑ p ∈ good X Y n, term X Y n p

theorem pair {n X Y p : ℕ} (hn : n ∈ Icc 2 (X-2)) (hp : p ∈ rows X Y n) :
    let q := (X-n)/p
    p.Prime ∧ q.Prime ∧ p ∈ Ioc Y (dual X Y) ∧ q ∈ Ioc Y (dual X Y) ∧
    n+p*q = X ∧ term X Y n p = vonMangoldt n * Real.log q := by
  obtain ⟨hi,hpr,hd,hq,hqp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have he := Nat.mul_div_cancel' hd
  have hq' : (X-n)/p ≤ dual X Y := by
    rw [dual,Nat.le_div_iff_mul_le (by omega)]
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ (show Y+1 ≤ p from (mem_Ioc.mp hi).1)).trans
      (he.le.trans (by omega))
  refine ⟨hpr,hqp,hi,mem_Ioc.mpr ⟨hq,hq'⟩,by omega,?_⟩
  simp [term,cell,hd,hq,weight,moebius_apply_prime hqp]

theorem at_most_two (X Y n : ℕ) : (rows X Y n).card ≤ 2 := by
  by_cases h : (rows X Y n).Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨_,_,hd,_,hq⟩ := mem_filter.mp hp
    have hs : rows X Y n ⊆ {p,(X-n)/p} := by
      intro u hu
      obtain ⟨_,hpr,hud,_⟩ := mem_filter.mp hu
      rw [← Nat.mul_div_cancel' hd] at hud
      rcases hpr.dvd_mul.mp hud with h1|h1
      · exact mem_insert.mpr (Or.inl (((mem_filter.mp hp).2.1.eq_one_or_self_of_dvd _ h1).resolve_left hpr.ne_one))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr ((hq.eq_one_or_self_of_dvd _ h1).resolve_left hpr.ne_one)))
    exact (card_le_card hs).trans (by simpa using card_insert_le p ({(X-n)/p} : Finset ℕ))
  simp [not_nonempty_iff_eq_empty.mp h]

theorem estimate {X n Y p : ℕ} (hn : n ∈ Icc 1 (X-2)) (hp : p ∈ rows X Y n) :
    0 ≤ term X Y n p ∧ term X Y n p ≤ (Real.log X)^2 := by
  obtain ⟨_,_,hd,hq,hpr⟩ := mem_filter.mp hp
  have ht : term X Y n p = vonMangoldt n * Real.log (((X-n)/p : ℕ) : ℝ) := by
    simp [term,cell,hd,hq,weight,moebius_apply_prime hpr]
  rw [ht,sq]
  have hl := Real.log_natCast_nonneg ((X-n)/p)
  have h1 := (mem_Icc.mp hn).1
  have h2 := (mem_Icc.mp hn).2
  have hu : vonMangoldt n ≤ Real.log X := vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast (show 0 < n from h1)) (by exact_mod_cast (show n ≤ X by omega)))
  exact ⟨mul_nonneg vonMangoldt_nonneg hl,mul_le_mul hu (Real.log_le_log
    (by exact_mod_cast hpr.pos) (by exact_mod_cast (Nat.div_le_self (X-n) p).trans (Nat.sub_le X n)))
    hl (Real.log_natCast_nonneg _)⟩

theorem nonneg (X Y : ℕ) : 0 ≤ balanced X Y :=
  sum_nonneg fun _ hn => sum_nonneg fun _ hp => (estimate hn hp).1

theorem gap (X Y : ℕ) :
    0 ≤ balanced X Y - main X Y ∧
    balanced X Y - main X Y ≤ (2*(Nat.sqrt X:ℝ)+dual X Y)* (2*(Real.log X)^2) := by
  let D := (candidates X).image (fun i => X-i) ∪ Icc 1 (dual X Y)
  have hc : D.card ≤ 2*Nat.sqrt X+dual X Y := (card_union_le _ _).trans
    (add_le_add (card_image_le.trans (count X)) (by simp))
  let f := fun n => (∑ p ∈ rows X Y n, term X Y n p) - ∑ p ∈ good X Y n, term X Y n p
  have hsub (n : ℕ) : good X Y n ⊆ rows X Y n := filter_subset _ _
  have hh (n : ℕ) (hn : n ∈ Icc 1 (X-2)) : 0 ≤ f n ∧ f n ≤ 2*(Real.log X)^2 := by
    refine ⟨sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg (hsub n)
      fun p hp _ => (estimate hn hp).1),?_⟩
    apply (sub_le_self _ (sum_nonneg fun p hp => (estimate hn (hsub n hp)).1)).trans
    apply (sum_le_sum (fun p hp => (estimate hn hp).2)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast at_most_two X Y n) (sq_nonneg _)
  have hs (n : ℕ) (hn : n ∈ Icc 1 (X-2)) (hf : f n ≠ 0) : n ∈ D := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    have hv : vonMangoldt n ≠ 0 := by
      intro h
      exact hf (by simp [f,term,h])
    have ht : vonMangoldt (X-(X-n)) ≠ 0 := by rwa [show X-(X-n)=n by omega]
    rcases prime_or_candidate (Nat.sub_le X n) ht with hpr|hpr
    · rw [show X-(X-n)=n by omega] at hpr
      by_contra hbad
      apply hf
      have he : good X Y n = rows X Y n := by
        apply filter_true_of_mem
        intro p hp
        refine ⟨hpr,fun hd => ?_⟩
        obtain ⟨hi,hp',hm,_⟩ := mem_filter.mp hp
        have hpn := Nat.dvd_sub' hd hm
        rw [show X-(X-n) = n by omega] at hpn
        have he := (hpr.eq_one_or_self_of_dvd _ hpn).resolve_left hp'.ne_one
        exact hbad (mem_union_right _ (mem_Icc.mpr ⟨hl,he ▸ (mem_Ioc.mp hi).2⟩))
      simp [f,he]
    exact mem_union_left _ (mem_image.mpr ⟨X-n,hpr,by omega⟩)
  rw [balanced,main,← sum_sub_distrib]
  refine ⟨sum_nonneg fun n hn => (hh n hn).1,?_⟩
  apply (le_abs_self _).trans
  apply (sparse X D _ (by positivity : 0 ≤ 2*(Real.log X)^2) f hs
    (fun n hn => by rw [abs_of_nonneg (hh n hn).1]; exact (hh n hn).2)).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem negligible {A : ℝ} (ha : 0 < A) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, let Y := ⌊cap X A⌋₊
    0 ≤ balanced X Y - main X Y ∧ balanced X Y - main X Y ≤ 2*UniformTransfer.scale X C := by
  filter_upwards [UniformTransfer.absorb C, Paper7Dual.order ha,
    margin (4*A+30+2+C) (1/2) (by norm_num)] with X hx he hm
  have hp : 0 < Real.log X := by linarith [hx.2.1]
  let Y := ⌊cap X A⌋₊
  have hsmall : 2*(dual X Y:ℝ)*(Real.log X)^2 ≤ UniformTransfer.scale X C := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he.2
      (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg (Real.log X))).trans
    rw [UniformTransfer.scale,le_div_iff₀ (by positivity),Paper7Dual.size]
    rw [root,← Real.sqrt_eq_rpow,Real.rpow_add hp,Real.rpow_add hp,Real.rpow_two] at hm
    nlinarith only [mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg X),Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) X)]
  have hbig := hx.2.2
  unfold UniformTransfer.minorCost at hbig
  refine ⟨(gap X Y).1,(gap X Y).2.trans ?_⟩
  linarith only [hbig,hsmall,show 0 ≤ (Nat.sqrt X:ℝ)*(Real.log X)^2 by positivity]

end

#print axioms pair
#print axioms at_most_two
#print axioms estimate
#print axioms nonneg
#print axioms gap
#print axioms negligible
end GoldbachZfcReduction.Paper7Balanced
