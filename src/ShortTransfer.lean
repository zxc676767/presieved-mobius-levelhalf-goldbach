import ShortBoxes

set_option autoImplicit false
namespace GoldbachZfcReduction.ShortTransfer
noncomputable section
open Finset ShortProjection ShortBoxes

def spec (s : Finset ℕ) (M H : ℕ) (b : ℕ → ℝ) (α : ℝ) :=
  ∑ j ∈ range (M+H), ‖F (box s H j) b α‖^2

theorem cont (s : Finset ℕ) (M H : ℕ) (b : ℕ → ℝ) :
    Continuous (spec s M H b) :=
  continuous_finset_sum _ fun _ _ => (continuousF _ _).norm.pow 2

theorem mean (u s : Finset ℕ) (M X H : ℕ) (b c : ℕ → ℝ)
    {K : ℝ} (hk : ∀ α ∈ Set.Icc (0:ℝ) 1, spec s M H b α ≤ K) :
    (∑ j ∈ range (M+H), ∑ n ∈ u, (piece s X H b c j n)^2) ≤
      K * ∑ k ∈ Icc X (X+H), (c k)^2 := by
  let t := Icc X (X+H)
  let g := fun α => ‖F t c α‖^2
  have hg : Continuous g := (continuousF _ _).norm.pow 2
  have hb := fun j => bessel u (box s H j) t b c
  refine (sum_le_sum (s:=range (M+H)) (fun j _ => hb j)).trans ?_
  rw [← intervalIntegral.integral_finset_sum (f:=fun j α =>
    ‖F (box s H j) b α‖^2 * ‖F t c α‖^2)
    (fun j _ => (((continuousF _ _).norm.pow 2).mul hg).intervalIntegrable _ _)]
  simp_rw [← sum_mul]
  rw [← energy,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one
    (((cont s M H b).mul hg).intervalIntegrable _ _)
    ((continuous_const.mul hg).intervalIntegrable _ _)
    fun α h => mul_le_mul_of_nonneg_right (hk α h) (sq_nonneg _)

theorem cancel {E D K H : ℝ} (hH : 0 < H) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hK : 0 ≤ K) (hh : H^2 * E^2 ≤ D * (2*H*(K*E))) :
    E ≤ 2 * D * (K/H) := by
  rcases hE.eq_or_lt with rfl|he
  · positivity
  rw [← mul_div_assoc,le_div_iff₀ hH]
  apply le_of_mul_le_mul_right _ (mul_pos hH he)
  convert hh using 1 <;> ring

theorem bound {s : Finset ℕ} {M : ℕ} (hs : ∀ m ∈ s, m ≤ M)
    (u : Finset ℕ) (X : ℕ) {H : ℕ} (hH : 0 < H) (a b : ℕ → ℝ)
    {K : ℝ} (hk : ∀ α ∈ Set.Icc (0:ℝ) 1, spec s M H b α ≤ K) :
    (∑ k ∈ Icc X (X+H), (output u s a b k)^2) ≤
      2 * (∑ n ∈ u, (a n)^2) * (K/H) := by
  let t := Icc X (X+H)
  let c := output u s a b
  let D := ∑ n ∈ u, (a n)^2
  have hD : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have hK := (show 0 ≤ spec s M H b 0 from sum_nonneg
    (s:=range (M+H)) (fun _ _ => sq_nonneg _)).trans (hk 0 ⟨le_rfl,zero_le_one⟩)
  have hc := sum_mul_sq_le_sq_mul_sq u a (row s t b c)
  rw [← duality] at hc
  change (∑ k ∈ t, c k * c k)^2 ≤ _ at hc
  simp only [← sq] at hc
  refine cancel (by positivity) (sum_nonneg fun _ _ => sq_nonneg _) hD hK ?_
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg (H:ℝ))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((overlap hs u X H b c).trans
    (mul_le_mul_of_nonneg_left (mean u s M X H b c hk) (by positivity))) hD

theorem maximum {s : Finset ℕ} {M : ℕ} (hs : ∀ m ∈ s, m ≤ M)
    (u : Finset ℕ) (X : ℕ) {H : ℕ} (hH : 0 < H) (a b : ℕ → ℝ) :
    ∃ α ∈ Set.Icc (0:ℝ) 1, (∀ β ∈ Set.Icc (0:ℝ) 1, spec s M H b β ≤ spec s M H b α) ∧
    (∑ k ∈ Icc X (X+H), (output u s a b k)^2) ≤
      2 * (∑ n ∈ u, (a n)^2) * (spec s M H b α/H) := by
  obtain ⟨α,hα,h⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (cont s M H b).continuousOn
  exact ⟨α,hα,fun _ hy => h hy,bound hs u X hH a b (fun _ hy => h hy)⟩

end

#print axioms cont
#print axioms mean
#print axioms cancel
#print axioms bound
#print axioms maximum
end GoldbachZfcReduction.ShortTransfer
