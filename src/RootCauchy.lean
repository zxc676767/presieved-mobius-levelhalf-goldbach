import RootLcmMoment
import PairAbel

set_option autoImplicit false
namespace GoldbachZfcReduction.RootCauchy
noncomputable section
open Finset Real RootMaxCorr RootLcmMoment RootTail PairAbel
open scoped Classical

theorem finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, (f i) ^ 2) * (∑ i ∈ s, (g i) ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hid : (∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2) =
      2 * ((∑ i ∈ s, (f i) ^ 2) * (∑ j ∈ s, (g j) ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) := by
    have hexp : ∀ i j : ι, (f i * g j - f j * g i) ^ 2 =
        (f i) ^ 2 * (g j) ^ 2 + (f j) ^ 2 * (g i) ^ 2 - 2 * ((f i * g i) * (f j * g j)) :=
      fun _ _ => by ring
    simp_rw [hexp, sum_sub_distrib, sum_add_distrib]
    have h1 : (∑ x ∈ s, ∑ y ∈ s, (f x) ^ 2 * (g y) ^ 2) =
        (∑ i ∈ s, (f i) ^ 2) * (∑ j ∈ s, (g j) ^ 2) := by
      rw [sum_mul]; exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    have h2 : (∑ x ∈ s, ∑ y ∈ s, (f y) ^ 2 * (g x) ^ 2) =
        (∑ i ∈ s, (f i) ^ 2) * (∑ j ∈ s, (g j) ^ 2) := by
      rw [sum_comm]; exact h1
    have h3 : (∑ x ∈ s, ∑ y ∈ s, 2 * ((f x * g x) * (f y * g y))) =
        2 * (∑ i ∈ s, f i * g i) ^ 2 := by
      simp only [sq, sum_mul, mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [h1, h2, h3]; ring
  linarith

theorem weighted_coprime_cauchy {X D H : ℕ} (hl : 1 ≤ log X) (M : ℕ → ℝ)
    (hnn : ∀ q ∈ coprimeCap X D H, 0 ≤ M q)
    (hub : ∀ q ∈ coprimeCap X D H, M q ≤ (X : ℝ) / q) :
    (∑ q ∈ coprimeCap X D H, (rSq q : ℝ) * M q) ≤
      √(16 * (X : ℝ) * log X * ∑ q ∈ coprimeCap X D H, M q) := by
  let S := coprimeCap X D H
  let u : ℕ → ℝ := fun q => (rSq q : ℝ) / √(q : ℝ)
  let v : ℕ → ℝ := fun q => √(q : ℝ) * M q
  have hprod : ∀ q ∈ S, (rSq q : ℝ) * M q = u q * v q := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hsq_ne : √(q : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hq1)
    dsimp [u, v]
    field_simp [hsq_ne]
    ring
  have hu2 : (∑ q ∈ S, (u q) ^ 2) ≤ 16 * log X := by
    have heq : ∀ q ∈ S, (u q) ^ 2 = ((rSq q : ℝ) ^ 2) / (q : ℝ) := by
      intro q _
      dsimp [u]
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    rw [sum_congr rfl heq]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)).trans ?_
    exact rSq_second_moment hl (min_le_left X _)
  have hv2 : (∑ q ∈ S, (v q) ^ 2) ≤ (X : ℝ) * ∑ q ∈ S, M q := by
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    have hq1 : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hMq : (q : ℝ) * M q ≤ (X : ℝ) := (le_div_iff₀' hq_pos).mp (hub q hq)
    dsimp [v]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hMq (hnn q hq)
  have hsum_nn : 0 ≤ ∑ q ∈ S, (rSq q : ℝ) * M q :=
    sum_nonneg fun q hq => mul_nonneg (Nat.cast_nonneg _) (hnn q hq)
  have hu_nn : 0 ≤ ∑ q ∈ S, (u q) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hv_nn : 0 ≤ ∑ q ∈ S, (v q) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_sq hsum_nn]
  apply Real.sqrt_le_sqrt
  rw [sum_congr rfl hprod]
  refine (finset_cauchy_schwarz S u v).trans ?_
  calc (∑ q ∈ S, (u q) ^ 2) * (∑ q ∈ S, (v q) ^ 2)
      ≤ (16 * log X) * ((X : ℝ) * ∑ q ∈ S, M q) :=
        mul_le_mul hu2 hv2 hv_nn (by linarith)
    _ = 16 * (X : ℝ) * log X * ∑ q ∈ S, M q := by ring

theorem small_cauchy {X : ℕ} (hl : 1 ≤ log X) (Y Z R D u t H : ℕ) :
    |small X Y Z R D u t H| ≤
      √(16 * (X : ℝ) * log X * ∑ q ∈ coprimeCap X D H, maxCorr X Y Z R q) :=
  (small_le X Y Z R D u t H).trans
    (weighted_coprime_cauchy hl (maxCorr X Y Z R)
      (fun q _ => maxCorr_nonneg X Y Z R q)
      (fun _ hq => maxCorr_bound (mem_Icc.mp (mem_filter.mp hq).1).1 X Y Z R))

theorem prefix_cauchy {H X t : ℕ} (hh : 0 < H) (hl : 1 ≤ log X) (ht : t ≤ X)
    (Y Z R D u : ℕ) :
    |PairPrefix.sum X Y Z R D u t| ≤
      2 * (X : ℝ) * log X / H +
        √(16 * (X : ℝ) * log X * ∑ q ∈ coprimeCap X D H, maxCorr X Y Z R q) := by
  have hsplit : PairPrefix.sum X Y Z R D u t =
      (PairPrefix.sum X Y Z R D u t - small X Y Z R D u t H) + small X Y Z R D u t H := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add (RootTail.error hh hl ht Y Z R D u)
    (small_cauchy hl Y Z R D u t H))

theorem splitLines_cauchy {X : ℕ} (hx : Even X) (hl : 1 ≤ log X) (Y Z R D : ℕ) :
    let H := ⌈(log X) ^ 4⌉₊
    |SplitLines.sum X Y Z R D| ≤
      8 * (X : ℝ) / log X +
        16 * √((X : ℝ) * (log X) ^ 5 * ∑ q ∈ coprimeCap X D H, maxCorr X Y Z R q) := by
  intro H
  have hlog_pos : 0 < log X := by linarith
  have hL4_ge : (1 : ℝ) ≤ (log X) ^ 4 := one_le_pow₀ hl
  have hH_pos : 0 < H := Nat.ceil_pos.mpr (by linarith)
  have hH_ge : (log X) ^ 4 ≤ (H : ℝ) := Nat.le_ceil _
  let S := ∑ q ∈ coprimeCap X D H, maxCorr X Y Z R q
  have hS_nn : 0 ≤ S := sum_nonneg fun q _ => maxCorr_nonneg X Y Z R q
  have hpref : ∀ u t : ℕ, t ≤ X → |PairPrefix.sum X Y Z R D u t| ≤
      2 * (X : ℝ) * log X / H + √(16 * (X : ℝ) * log X * S) :=
    fun u t ht => prefix_cauchy hH_pos hl ht Y Z R D u
  have hab := PairAbel.bound hx hpref
  apply hab.trans
  have hterm1 : 4 * (2 * (X : ℝ) * log X / H) * (log X) ^ 2 ≤ 8 * (X : ℝ) / log X := by
    have hH_rpos : (0 : ℝ) < H := by exact_mod_cast hH_pos
    have heq : 4 * (2 * (X : ℝ) * log X / H) * (log X) ^ 2 =
        (8 * (X : ℝ) * (log X) ^ 3) / H := by ring
    rw [heq, div_le_div_iff₀ hH_rpos hlog_pos]
    calc 8 * (X : ℝ) * (log X) ^ 3 * log X
        = 8 * (X : ℝ) * (log X) ^ 4 := by ring
      _ ≤ 8 * (X : ℝ) * H := mul_le_mul_of_nonneg_left hH_ge (by positivity)
  have hterm2 : 4 * √(16 * (X : ℝ) * log X * S) * (log X) ^ 2 =
      16 * √((X : ℝ) * (log X) ^ 5 * S) := by
    have h4L2_nn : 0 ≤ 4 * (log X) ^ 2 := by positivity
    calc 4 * √(16 * (X : ℝ) * log X * S) * (log X) ^ 2
        = √((4 * (log X) ^ 2) ^ 2) * √(16 * (X : ℝ) * log X * S) := by
          rw [Real.sqrt_sq h4L2_nn]; ring
      _ = √((4 * (log X) ^ 2) ^ 2 * (16 * (X : ℝ) * log X * S)) := by
          rw [← Real.sqrt_mul (sq_nonneg _)]
      _ = √((16 : ℝ) ^ 2 * ((X : ℝ) * (log X) ^ 5 * S)) := by congr 1; ring
      _ = 16 * √((X : ℝ) * (log X) ^ 5 * S) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
  linarith

end

#print axioms finset_cauchy_schwarz
#print axioms weighted_coprime_cauchy
#print axioms small_cauchy
#print axioms prefix_cauchy
#print axioms splitLines_cauchy
end GoldbachZfcReduction.RootCauchy
