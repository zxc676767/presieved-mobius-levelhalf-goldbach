import SquareScales

/- Paper 7, Theorem 1.2. This is an implication. Its two analytic inputs
   concern ordinary progression errors and a one-variable Möbius sum. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Square
noncomputable section
open Filter Finset SquareScales SquareTransfer SquareFactors UniformTransfer
open ArithmeticFunction (vonMangoldt moebius)

def plain (m u : ℕ) := ∑ b ∈ (Icc 1 u).filter (fun b => Nat.Coprime b m),
  (moebius b:ℝ)/(Nat.totient b:ℝ)

theorem plain_eq (X a u : ℕ) :
    LogMoment.partialSum (SquareMain.coeff X a) u = plain (a*X) u := by
  simp only [LogMoment.partialSum,SquareMain.coeff,plain,sum_filter,
    LevelHalf.localFactor,mul_ite,mul_zero,div_eq_mul_inv]

theorem restrict {X Q q : ℕ} {A B : ℝ} {F : ℕ → ℝ} (h : q ≤ Q)
    (hf : PrefixInput X Q A B F) : PrefixInput X q A B F := by
  have hs : Icc 2 q ⊆ Icc 2 Q := Icc_subset_Icc le_rfl h
  exact ⟨⟨fun d hd => hf.bounds.nonneg d (hs hd),
    fun d hd => hf.bounds.coprime d (hs hd)⟩,
    (sum_le_sum_of_subset_of_nonneg hs (fun d hd _ => hf.bounds.nonneg d hd)).trans hf.total⟩

theorem unconditional_truncation {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ y : ℝ, root X (1/3) ≤ y → y ≤ cap X A →
      |branch X ⌊y⌋₊ - ∑ a ∈ Icc 2 (Z X A),
        SquareCoordinates.block ⌊y⌋₊ a (WeightedPan.psi X)| ≤ 9*scale X A := by
  filter_upwards [ranges ha] with X hx
  obtain ⟨hl,hc,hz,hr⟩ := hx
  intro y hlo hhi
  obtain ⟨h1,_,_,_,h5⟩ := hr y hlo hhi
  have hy := h5.trans (Nat.sqrt_le_self X)
  have hu := h1.trans hy
  have hpow := (small_costs hl (Nat.zero_le _)).2.1.trans hc
  simp only [Nat.cast_zero,zero_mul,add_zero] at hpow
  have ht := SquareTail.log_tail (hz.trans hu) hl hy hu A (Nat.lt_floor_add_one _).le
  rw [SquareTransfer.split hz hu,show ∀ x y z : ℝ, x+y+z-y=x+z from fun _ _ _ => by ring]
  apply (abs_add_le _ _).trans
  exact (add_le_add ((power_abs (hz.trans hu)).trans hpow)
    ((abs_sum_le_sum_abs _ _).trans ht)).trans (le_of_eq (by ring))

def PlainInput (X : ℕ) (A C : ℝ) : Prop :=
  ∀ a ∈ Icc 2 (Z X A), ∀ u : ℕ, root X (1/4) ≤ u → u ≤ Nat.sqrt X →
    |plain (a*X) u| ≤ C/(Real.log X)^(A+3)

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ (B C : ℝ) (F : ℕ → ℝ),
      PrefixInput X (level X A) (2*A+5) B F → 0 ≤ C → PlainInput X A C →
      ∀ y : ℝ, root X (1/3) ≤ y → y ≤ cap X A →
        |branch X ⌊y⌋₊| ≤ (10+2*B+12*C)*scale X A := by
  filter_upwards [ranges ha] with X hx
  obtain ⟨hl,hc,hz,hr⟩ := hx
  intro B C F hf hp hm y hlo hhi
  obtain ⟨h1,h2,h3,h4,h5⟩ := hr y hlo hhi
  apply estimate hz h1 (h5.trans (Nat.sqrt_le_self X)) hl rfl
    (h3.trans h4) hc hp _ (restrict h3 hf)
  intro a ha' u hu
  rw [plain_eq]
  exact hm a ha' u (h2.trans (by exact_mod_cast (mem_Icc.mp hu).1)) ((mem_Icc.mp hu).2.trans h5)

/-- Independent inputs. The constants and thresholds must work for ALL
    sufficiently large even targets, not merely a density-one set. -/
structure Inputs : Prop where
  progressions : ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 ≤ B ∧
    ∀ᶠ X : ℕ in atTop, Even X → ∃ F : ℕ → ℝ, PrefixInput X (level X A) (2*A+5) B F
  mobius : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ X : ℕ in atTop, Even X → PlainInput X A C

def PartTwo : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ X : ℕ in atTop, Even X → ∀ y : ℝ, root X (1/3) ≤ y → y ≤ cap X A →
      |branch X ⌊y⌋₊| ≤ K * scale X A

theorem conditional (h : Inputs) : PartTwo := by
  intro A ha
  obtain ⟨B,hb,hf⟩ := h.progressions A ha
  obtain ⟨C,hc,hm⟩ := h.mobius A ha
  refine ⟨10+2*B+12*C,by positivity,?_⟩
  filter_upwards [uniform ha,hf,hm] with X hx hp hs
  intro he
  obtain ⟨F,hF⟩ := hp he
  exact hx B C F hF hc (hs he)

theorem radical_and_tail (h : Inputs) :
    (∀ s d : ℕ, 1 < s → Squarefree d → Nat.Coprime d s →
      -(∑ r ∈ (rad s).divisors, (moebius (r*d):ℝ)*Real.log (r*d:ℕ)) =
      (moebius d:ℝ)*vonMangoldt (rad s)) ∧
    (∀ s d : ℕ, 1 < s → Squarefree d → Nat.Coprime d s → 2 ≤ s.primeFactors.card →
      -(∑ r ∈ (rad s).divisors, (moebius (r*d):ℝ)*Real.log (r*d:ℕ)) = 0) ∧
    (∀ p k d : ℕ, p.Prime → 0 < k → Squarefree d → Nat.Coprime d (p^k) →
      -(∑ r ∈ (rad (p^k)).divisors, (moebius (r*d):ℝ)*Real.log (r*d:ℕ)) =
      (moebius d:ℝ)*Real.log p) ∧ PartTwo :=
  ⟨fun _ _ => radical_formula,fun _ _ => two_prime_factors,fun _ _ _ => one_prime_factor,
    conditional h⟩

end

#print axioms unconditional_truncation
#print axioms plain_eq
#print axioms restrict
#print axioms uniform
#print axioms conditional
#print axioms radical_and_tail
end GoldbachZfcReduction.Paper7Square
