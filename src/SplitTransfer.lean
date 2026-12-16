import SplitWeights

set_option autoImplicit false
namespace GoldbachZfcReduction.SplitTransfer
noncomputable section
open Filter Finset Real PowerDensities PowerLengths UniformTransfer SquareScales
open RoughThin RoughTail CollarPower SplitWeights
open ArithmeticFunction (vonMangoldt)
open scoped Classical

theorem error {B : ℝ} (hb : 0 ≤ B)
    (hB : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ B*root n (1/8))
    {X Y : ℕ} (hx : 0 < X) (D : ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p ∈ Ioc Y X, ∀ m ∈ Ioc Y (stop X p), |f p m| ≤ 2) :
    |full X Y D f - primeForm X Y D f| ≤
      4*B*(root X (1/8)*(log X)^2 * SplitMass.mass X Y) := by
  have hl := log_natCast_nonneg X
  have hr : 0 ≤ root X (1/8) := by unfold root; positivity
  have hv : (∑ p ∈ Ioc Y X, ∑ _m ∈ Ioc Y (stop X p), removed X p) = SplitMass.mass X Y :=
    transpose X Y (fun p _ => removed X p)
  have ht : (∑ p ∈ Ioc Y X, ∑ m ∈ Ioc Y (stop X p), (removed X p+removed X m)) =
      2*SplitMass.mass X Y := by
    simp only [sum_add_distrib,hv]
    rw [two_mul]; rfl
  let M := B * root X (1/8) * log X * 2 * log X
  have he : M*(2*SplitMass.mass X Y) = 4*B*(root X (1/8)*(log X)^2 * SplitMass.mass X Y) := by
    unfold M;ring
  rw [← he,← ht,full,primeForm,bilinear,bilinear,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun p hp => ?_
  rw [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun m hm => ?_
  have hu := (mem_filter.mp ((interval p X Y hp) ▸ hm :
    m ∈ (Ioc Y X).filter fun m => p*m ≤ X-2)).2
  have hpos := Nat.mul_pos (show 0 < p by have := (mem_Ioc.mp hp).1; omega)
    (show 0 < m by have := (mem_Ioc.mp hm).1; omega)
  have hz := pointwise hB hb (by omega : 0 < X-p*m) (Nat.sub_le _ _) D
  rw [← mul_sub,abs_mul,abs_mul]
  unfold M
  rw [mul_assoc _ (log X) (removed X p + removed X m)]
  exact mul_le_mul (mul_le_mul hz (hf p hp m hm) (abs_nonneg _) (by positivity))
    (tensor hx hp hm) (abs_nonneg _) (by positivity)

theorem uniform (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      let Y := cut X ε
      ∀ D : ℕ, ∀ f : ℕ → ℕ → ℝ,
        (∀ p ∈ Ioc Y X, ∀ m ∈ Ioc Y (stop X p), |f p m| ≤ 2) →
        |full X Y D f - primeForm X Y D f| ≤ C*scale X A := by
  obtain ⟨B,hb,hB⟩ := Paper4Divisors.divisor_growth
  refine ⟨72*B,by positivity,?_⟩
  filter_upwards [SplitMass.budget A,eventually_ge_atTop 1] with X h hx
  intro ε h0 h1 Y D f hf
  apply (error hb.le hB hx D f hf).trans
  exact (mul_le_mul_of_nonneg_left (h ε h0 h1) (by positivity : 0 ≤ 4*B)).trans
    (le_of_eq (by ring))

end

#print axioms error
#print axioms uniform
end GoldbachZfcReduction.SplitTransfer
