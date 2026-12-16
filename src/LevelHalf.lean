import PrimePowerBudget

/- Paper 7, thm:level-half (i). Explicit finite inputs, no BV or PNT assumed by Lean. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.LevelHalf
noncomputable section
open Finset Paper7Cut PrimePowerBudget WeightedPan
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

def prog (X d L : ℕ) : ℝ :=
  ∑ n ∈ (Icc L (X-2)).filter (fun n => Nat.ModEq d n X), vonMangoldt n

def localFactor (X d : ℕ) : ℝ :=
  if Nat.Coprime d X then (Nat.totient d : ℝ)⁻¹ else 0

def approxError (Y : ℕ) (v u : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 2 Y, |weight d| * |v d - u d|

def full (X d : ℕ) : ℝ := X * localFactor X d
def short (X Y d : ℕ) : ℝ := (dual X Y : ℝ) * (d * localFactor X d)
def cut (X Y d : ℕ) := max 1 (X - d*dual X Y)

/-- Neither the signed cut discrepancy, the Goldbach sum, nor positivity
    occurs in these four analytic inputs. Nonunits are charged in full. -/
structure Estimates (X Y : ℕ) (σ A B C D : ℝ) : Prop where
  full_err : approxError Y (fun d => prog X d 1) (full X) ≤ A
  short_err : approxError Y (fun d => prog X d (cut X Y d)) (short X Y) ≤ B
  full_mean : |(∑ d ∈ Icc 2 Y, weight d * localFactor X d) - σ| ≤ C
  short_mean : |∑ d ∈ Icc 2 Y, weight d * (d * localFactor X d)| ≤ D

theorem compare (Y : ℕ) (v u : ℕ → ℝ) :
    |(∑ d ∈ Icc 2 Y, weight d * v d) - (∑ d ∈ Icc 2 Y, weight d * u d)| ≤
      approxError Y v u := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [approxError, ← mul_sub,abs_mul,le_refl]

theorem discrepancy_bound {X Y : ℕ} {σ A B C D : ℝ} (hy : 1 ≤ Y)
    (h : Estimates X Y σ A B C D) :
    |discrepancy X (dual X Y) Y| ≤ B + (dual X Y : ℝ)*D := by
  have he := (compare Y (fun d => prog X d (cut X Y d)) (short X Y)).trans h.short_err
  have hf : (∑ d ∈ Icc 2 Y, weight d * short X Y d) =
      (dual X Y : ℝ) * ∑ d ∈ Icc 2 Y, weight d * (d * localFactor X d) := by
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold short
    ring
  rw [hf] at he
  have hm := mul_le_mul_of_nonneg_left h.short_mean (Nat.cast_nonneg (α:=ℝ) (dual X Y))
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (dual X Y)), ← abs_mul] at hm
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (dual X Y))] at hm
  rw [fubini_flip X _ _ hy]
  change |∑ d ∈ Icc 2 Y, weight d * prog X d (cut X Y d)| ≤ _
  have ht := (abs_sub_abs_le_abs_sub _ _).trans he
  linarith

theorem small_bound {X Y : ℕ} {σ A B C D : ℝ} (h : Estimates X Y σ A B C D) :
    |S1 X Y - X*σ| ≤ A + (X:ℝ)*C := by
  have he := (compare Y (fun d => prog X d 1) (full X)).trans h.full_err
  have hf : (∑ d ∈ Icc 2 Y, weight d * full X d) =
      (X:ℝ) * ∑ d ∈ Icc 2 Y, weight d * localFactor X d := by
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold full
    ring
  rw [hf] at he
  have hm := mul_le_mul_of_nonneg_left h.full_mean (Nat.cast_nonneg (α:=ℝ) X)
  have ha : |(X:ℝ) * (∑ d ∈ Icc 2 Y, weight d * localFactor X d) - X*σ| ≤ X*C := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hm
  change |(∑ d ∈ Icc 2 Y, weight d * prog X d 1) - X*σ| ≤ _
  exact (abs_sub_le _ _ _).trans (add_le_add he ha)

theorem static_formula {X Y : ℕ} {σ A B C D : ℝ} (hy : 1 ≤ Y)
    (h : Estimates X Y σ A B C D) :
    |R X - (X*σ + ∑ e ∈ Icc 1 (dual X Y), S2 X e (X-2))| ≤
      A + (X:ℝ)*C + (B + (dual X Y : ℝ)*D) :=
  static_error X Y hy _ _ _ (small_bound h) (discrepancy_bound hy h)

/-- A positive weighted count can come entirely from powers. Remove both ends. -/
theorem primes_of_margin (X : ℕ)
    (h : 4 * (Nat.sqrt X : ℝ) * (Real.log X)^2 < R X) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=X := by
  let S := candidates X
  let U := S ∪ S.image (fun n => X-n)
  have hu : U.card ≤ 4*Nat.sqrt X := by
    have h1 : S.card ≤ 2*Nat.sqrt X := count X
    have h2 : (S.image (fun n => X-n)).card ≤ S.card := card_image_le
    exact (card_union_le _ _).trans (by omega)
  rw [remove_end] at h
  by_contra bad
  have hs : ∀ n ∈ Icc 1 (X-2), vonMangoldt n * vonMangoldt (X-n) ≠ 0 → n ∈ U := by
    intro n hn hv
    obtain ⟨_,_⟩ := mem_Icc.mp hn
    rcases prime_or_candidate (by omega : n ≤ X) (right_ne_zero_of_mul hv) with hp|hp
    · have hne : vonMangoldt (X-(X-n)) ≠ 0 := by
        rw [show X-(X-n) = n by omega]
        exact left_ne_zero_of_mul hv
      rcases prime_or_candidate (Nat.sub_le X n) hne with hq|hq
      · exact (bad ⟨X-n,X-(X-n),hp,hq,by omega⟩).elim
      · exact mem_union_right _ (mem_image.mpr ⟨X-n,hq,by omega⟩)
    · exact mem_union_left _ hp
  have hb := sparse X U ((Real.log X)^2) (sq_nonneg _)
    (fun n => vonMangoldt n * vonMangoldt (X-n)) hs (by
      intro n hn
      rw [abs_of_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)]
      exact pointwise hn)
  exact (not_le.mpr h) ((le_abs_self _).trans (hb.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (sq_nonneg _))))

theorem prime_pair {X Y : ℕ} {σ A B C D δ : ℝ} (hy : 1 ≤ Y)
    (h : Estimates X Y σ A B C D)
    (cancel : |∑ e ∈ Icc 1 (dual X Y), S2 X e (X-2)| ≤ (1-δ)*X*σ)
    (margin : A + (X:ℝ)*C + (B + (dual X Y : ℝ)*D) +
      4*(Nat.sqrt X : ℝ)*(Real.log X)^2 < δ*X*σ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=X := by
  apply primes_of_margin
  linarith [(abs_le.mp (static_formula hy h)).1, (abs_le.mp cancel).1]

end

#print axioms compare
#print axioms discrepancy_bound
#print axioms small_bound
#print axioms static_formula
#print axioms primes_of_margin
#print axioms prime_pair
end GoldbachZfcReduction.LevelHalf
