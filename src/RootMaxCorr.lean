import RootTail

set_option autoImplicit false
namespace GoldbachZfcReduction.RootMaxCorr
noncomputable section
open Finset Real Filter RootProducts RootCorr RootExpand RootTail WeightedPan SquareFactors
open scoped Classical
open ArithmeticFunction (moebius abs_moebius_le_one)

def rSq (q : ℕ) : ℕ := (squareRoots q).card

def capQ (X D H : ℕ) : ℕ := min X (dual X D * H ^ 2)

def coprimeCap (X D H : ℕ) : Finset ℕ :=
  (Icc 1 (capQ X D H)).filter fun q => q.Coprime X

def maxCorr (X Y Z R q : ℕ) : ℝ :=
  (range (X + 1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero X))
    fun v => |corr X Y Z R q v|

def unifMaxCorr (X Y₀ Z R q : ℕ) : ℝ :=
  (Icc Y₀ (max Y₀ X)).sup' (nonempty_Icc.mpr (le_max_left Y₀ X))
    fun Y => maxCorr X Y Z R q

theorem corr_eq_zero_of_gt {X Y Z R q : ℕ} (hq : X < q) (v : ℕ) :
    corr X Y Z R q v = 0 := by
  unfold corr
  apply sum_eq_zero
  intro n hn
  unfold summand
  refine if_neg ?_
  rintro ⟨_, hdv⟩
  have hb := bounds hn
  have hle : q ≤ X - n := Nat.le_of_dvd (Nat.sub_pos_of_lt hb.2.1) hdv
  omega

theorem maxCorr_nonneg (X Y Z R q : ℕ) : 0 ≤ maxCorr X Y Z R q := by
  have h0 : 0 ∈ range (X + 1) := mem_range.mpr (Nat.succ_pos X)
  exact (abs_nonneg _).trans (le_sup' (fun v => |corr X Y Z R q v|) h0)

theorem le_maxCorr {X Y Z R q v : ℕ} (hv : v ≤ X) :
    |corr X Y Z R q v| ≤ maxCorr X Y Z R q :=
  le_sup' (fun u => |corr X Y Z R q u|) (mem_range.mpr (Nat.lt_succ_of_le hv))

theorem maxCorr_bound {q : ℕ} (hq : 0 < q) (X Y Z R : ℕ) :
    maxCorr X Y Z R q ≤ (X : ℝ) / q :=
  sup'_le _ _ fun v _ => RootCorr.bound hq X Y Z R v

theorem maxCorr_vanish {X q : ℕ} (h : ¬ q.Coprime X) (Y Z R : ℕ) :
    maxCorr X Y Z R q = 0 := by
  apply le_antisymm _ (maxCorr_nonneg X Y Z R q)
  refine sup'_le _ _ fun v _ => ?_
  rw [RootCorr.vanish h Y Z R v, abs_zero]

theorem maxCorr_eq_zero_of_gt {X q : ℕ} (hq : X < q) (Y Z R : ℕ) :
    maxCorr X Y Z R q = 0 := by
  apply le_antisymm _ (maxCorr_nonneg X Y Z R q)
  refine sup'_le _ _ fun v _ => ?_
  rw [corr_eq_zero_of_gt hq v, abs_zero]

theorem unifMaxCorr_nonneg (X Y₀ Z R q : ℕ) : 0 ≤ unifMaxCorr X Y₀ Z R q :=
  (maxCorr_nonneg X Y₀ Z R q).trans
    (le_sup' (fun Y => maxCorr X Y Z R q) (mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩))

theorem maxCorr_le_unifMaxCorr {X Y₀ Y Z R q : ℕ} (hlo : Y₀ ≤ Y) (hhi : Y ≤ X) :
    maxCorr X Y Z R q ≤ unifMaxCorr X Y₀ Z R q :=
  le_sup' (fun Y' => maxCorr X Y' Z R q) (mem_Icc.mpr ⟨hlo, hhi.trans (le_max_right _ _)⟩)

theorem unifMaxCorr_bound {q : ℕ} (hq : 0 < q) (X Y₀ Z R : ℕ) :
    unifMaxCorr X Y₀ Z R q ≤ (X : ℝ) / q :=
  sup'_le _ _ fun Y _ => maxCorr_bound hq X Y Z R

theorem unifMaxCorr_vanish {X q : ℕ} (h : ¬ q.Coprime X) (Y₀ Z R : ℕ) :
    unifMaxCorr X Y₀ Z R q = 0 := by
  apply le_antisymm _ (unifMaxCorr_nonneg X Y₀ Z R q)
  refine sup'_le _ _ fun Y _ => ?_
  rw [maxCorr_vanish h Y Z R]

theorem small_le (X Y Z R D u t H : ℕ) :
    |small X Y Z R D u t H| ≤
      ∑ q ∈ coprimeCap X D H, (rSq q : ℝ) * maxCorr X Y Z R q := by
  have hstop : ∀ b : ℕ, stop X D t b ≤ X := fun b =>
    (min_le_right t _).trans (Nat.sub_le X _)
  have hblk : ∀ b a : ℕ, |block X Y Z R D t b a| ≤ maxCorr X Y Z R (b * a ^ 2) := by
    intro b a
    have hm : |(moebius a : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := a))
    rw [block, abs_mul, abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (le_maxCorr (hstop b))
  have hstep1 : |small X Y Z R D u t H| ≤
      ∑ b ∈ Ioc u (dual X D), ∑ a ∈ Icc 1 (min H X), maxCorr X Y Z R (b * a ^ 2) := by
    unfold small
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun b _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => hblk b a))
  have hindex : ∀ b ∈ Ioc u (dual X D), ∀ a ∈ Icc 1 (min H X),
      maxCorr X Y Z R (b * a ^ 2) =
        ∑ q ∈ Icc 1 (capQ X D H), if b * a ^ 2 = q then maxCorr X Y Z R q else 0 := by
    intro b hb a ha
    have hb1 : 1 ≤ b := Nat.zero_lt_of_lt (mem_Ioc.mp hb).1
    have hb2 : b ≤ dual X D := (mem_Ioc.mp hb).2
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    have haH : a ≤ H := (mem_Icc.mp ha).2.trans (min_le_left H X)
    have hpos : 1 ≤ b * a ^ 2 := Nat.mul_pos hb1 (pow_pos ha1 2)
    have hmul : b * a ^ 2 ≤ dual X D * H ^ 2 :=
      Nat.mul_le_mul hb2 (Nat.pow_le_pow_left haH 2)
    by_cases hleX : b * a ^ 2 ≤ X
    · have hmem : b * a ^ 2 ∈ Icc 1 (capQ X D H) :=
        mem_Icc.mpr ⟨hpos, le_min hleX hmul⟩
      rw [sum_ite_eq, if_pos hmem]
    · have hgt : X < b * a ^ 2 := lt_of_not_ge hleX
      have hnot : b * a ^ 2 ∉ Icc 1 (capQ X D H) := by
        intro hm
        have hq := (mem_Icc.mp hm).2.trans (min_le_left X _)
        omega
      rw [sum_ite_eq, if_neg hnot, maxCorr_eq_zero_of_gt hgt]
  have hrew : (∑ b ∈ Ioc u (dual X D), ∑ a ∈ Icc 1 (min H X), maxCorr X Y Z R (b * a ^ 2)) =
      ∑ q ∈ Icc 1 (capQ X D H),
        (∑ a ∈ Icc 1 (min H X), ∑ b ∈ Ioc u (dual X D),
          if b * a ^ 2 = q then (1 : ℝ) else 0) * maxCorr X Y Z R q := by
    calc (∑ b ∈ Ioc u (dual X D), ∑ a ∈ Icc 1 (min H X), maxCorr X Y Z R (b * a ^ 2))
        = ∑ b ∈ Ioc u (dual X D), ∑ a ∈ Icc 1 (min H X),
            ∑ q ∈ Icc 1 (capQ X D H), if b * a ^ 2 = q then maxCorr X Y Z R q else 0 :=
          sum_congr rfl fun b hb => sum_congr rfl fun a ha => hindex b hb a ha
      _ = ∑ a ∈ Icc 1 (min H X), ∑ b ∈ Ioc u (dual X D),
            ∑ q ∈ Icc 1 (capQ X D H), if b * a ^ 2 = q then maxCorr X Y Z R q else 0 := sum_comm
      _ = ∑ a ∈ Icc 1 (min H X), ∑ q ∈ Icc 1 (capQ X D H),
            ∑ b ∈ Ioc u (dual X D), if b * a ^ 2 = q then maxCorr X Y Z R q else 0 :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ q ∈ Icc 1 (capQ X D H), ∑ a ∈ Icc 1 (min H X),
            ∑ b ∈ Ioc u (dual X D), if b * a ^ 2 = q then maxCorr X Y Z R q else 0 := sum_comm
      _ = _ := by
          refine sum_congr rfl fun q _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun b _ => ?_
          split_ifs <;> ring
  have hmult : ∀ q ∈ Icc 1 (capQ X D H),
      (∑ a ∈ Icc 1 (min H X), ∑ b ∈ Ioc u (dual X D),
        if b * a ^ 2 = q then (1 : ℝ) else 0) ≤ (rSq q : ℝ) := by
    intro q hq
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    have hinner : ∀ a ∈ Icc 1 (min H X),
        (∑ b ∈ Ioc u (dual X D), if b * a ^ 2 = q then (1 : ℝ) else 0) ≤
          if a ∈ squareRoots q then (1 : ℝ) else 0 := by
      intro a ha
      have ha2_pos : 0 < a ^ 2 := pow_pos (mem_Icc.mp ha).1 2
      by_cases hdvd : a ^ 2 ∣ q
      · have hmem : a ∈ squareRoots q := (roots_iff hq0).mpr hdvd
        rw [if_pos hmem]
        have heq_iff : ∀ b : ℕ, b * a ^ 2 = q ↔ q / a ^ 2 = b := by
          intro b
          constructor
          · intro h
            apply Nat.eq_of_mul_eq_mul_right ha2_pos
            rw [Nat.div_mul_cancel hdvd, h]
          · rintro rfl
            exact Nat.div_mul_cancel hdvd
        simp_rw [heq_iff]
        rw [sum_ite_eq]
        split_ifs <;> norm_num
      · have hnmem : a ∉ squareRoots q := fun hm => hdvd ((roots_iff hq0).mp hm)
        rw [if_neg hnmem]
        have hzero : (∑ b ∈ Ioc u (dual X D), if b * a ^ 2 = q then (1 : ℝ) else 0) = 0 := by
          refine sum_eq_zero fun b _ => if_neg ?_
          intro h
          exact hdvd ⟨b, by rw [← h, mul_comm]⟩
        rw [hzero]
    calc (∑ a ∈ Icc 1 (min H X), ∑ b ∈ Ioc u (dual X D),
            if b * a ^ 2 = q then (1 : ℝ) else 0)
        ≤ ∑ a ∈ Icc 1 (min H X), if a ∈ squareRoots q then (1 : ℝ) else 0 :=
          sum_le_sum hinner
      _ ≤ ∑ a ∈ squareRoots q, (1 : ℝ) := by
          rw [← sum_filter]
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le_one)
          intro a ha
          exact (mem_filter.mp ha).2
      _ = (rSq q : ℝ) := by simp [rSq]
  have hcop : (∑ q ∈ Icc 1 (capQ X D H), (rSq q : ℝ) * maxCorr X Y Z R q) =
      ∑ q ∈ coprimeCap X D H, (rSq q : ℝ) * maxCorr X Y Z R q := by
    symm
    apply sum_subset (filter_subset _ _)
    intro q hq hnot
    have hnc : ¬ q.Coprime X := fun hc => hnot (mem_filter.mpr ⟨hq, hc⟩)
    rw [maxCorr_vanish hnc, mul_zero]
  apply hstep1.trans
  rw [hrew, ← hcop]
  exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hmult q hq) (maxCorr_nonneg X Y Z R q)

end

#print axioms corr_eq_zero_of_gt
#print axioms maxCorr_nonneg
#print axioms le_maxCorr
#print axioms maxCorr_bound
#print axioms maxCorr_vanish
#print axioms maxCorr_eq_zero_of_gt
#print axioms unifMaxCorr_nonneg
#print axioms maxCorr_le_unifMaxCorr
#print axioms unifMaxCorr_bound
#print axioms unifMaxCorr_vanish
#print axioms small_le
end GoldbachZfcReduction.RootMaxCorr
