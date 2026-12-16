/-
Module 28. Fixed-target comparison using the total number of prime factors
modulo 12. The analytic inputs and the new discrepancy hypothesis are explicit.
-/
import GoldbachZfcReduction.ContinuumSimplexBridgeSubsetPeelingAndWeightedSubblock

set_option autoImplicit false
open Finset
namespace GoldbachZfcReduction.CyclicComparison
noncomputable section

def window (X : ℕ) : Finset ℕ :=
  (Ioo 1 (X / 2)).filter (fun m => Nat.Coprime m X)
def rough (X : ℕ) : Finset ℕ :=
  (window X).filter fun m => X ≤ m.minFac ^ 12
def chosen (m : ℕ) : Prop := ArithmeticFunction.cardFactors m % 12 = 1
instance (m : ℕ) : Decidable (chosen m) := by unfold chosen; infer_instance

/-- The periodic test is exact only on the rough part of the window. -/
theorem chosen_iff {X m : ℕ} (hm : m ∈ rough X) :
    chosen m ↔ m.Prime := by
  obtain ⟨ha,hz⟩ := mem_filter.mp hm
  obtain ⟨hlo,hhi⟩ := mem_Ioo.mp (mem_filter.mp ha).1
  have hp := minFac_pow_cardFactors_le (show m ≠ 0 by omega)
  have hlt : ArithmeticFunction.cardFactors m < 12 := by
    by_contra! hn
    have hpow : m.minFac ^ 12 ≤ m.minFac ^ ArithmeticFunction.cardFactors m :=
      Nat.pow_le_pow_right (Nat.minFac_pos m) hn
    omega
  unfold chosen
  rw [Nat.mod_eq_of_lt hlt, ArithmeticFunction.cardFactors_eq_one_iff_prime]

theorem prime_chosen {m : ℕ} (h : m.Prime) : chosen m := by
  unfold chosen
  rw [ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr h]

def actual (X m : ℕ) : ℝ :=
  if (X-m).Prime then Real.log ((X-m : ℕ) : ℝ) else 0

def model (X m : ℕ) : ℝ :=
  if Nat.Coprime m X then goldbachSingularSeries X * oddPrimeFactorRatioProd m else 0

def unitMass (X : ℕ) : ℝ := goldbachSingularSeries X * (X / (2:ℝ)) / Real.log X

def mixed (X m : ℕ) : ℝ :=
  if chosen m then actual X m else model X m

def omitted (X m : ℕ) : ℝ :=
  if chosen m then 0 else actual X m - model X m

theorem omitted_prime {m : ℕ} (h : m.Prime) (X : ℕ) : omitted X m = 0 := by
  exact if_pos (prime_chosen h)

theorem composite_only {X m : ℕ} (h : omitted X m ≠ 0) : ¬m.Prime :=
  fun hp => h (omitted_prime hp X)

def moduli (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun d => d^3 < X ∧ Nat.Coprime d X ∧ Squarefree d ∧
    ∀ p ∈ d.primeFactors, p^12 < X

def block (X d : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ m ∈ (window X).filter (fun m => d ∣ m), a m

def error (X : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ d ∈ moduli X, |block X d a - (X:ℝ)/(2 * (Nat.totient d:ℝ))|

def discrepancy (X : ℕ) : ℝ :=
  ∑ d ∈ moduli X, |block X d (omitted X)|

def sift (X : ℕ) (a : ℕ → ℝ) : ℝ := ∑ m ∈ rough X, a m

def primes (X : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ m ∈ rough X, if m.Prime then a m else 0

theorem block_split (X d : ℕ) :
    block X d (mixed X) = block X d (actual X) - block X d (omitted X) := by
  unfold block
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : chosen m <;> simp [mixed, omitted, h]

theorem error_le (X : ℕ) :
    error X (mixed X) ≤ error X (actual X) + discrepancy X := by
  unfold error discrepancy
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [block_split, sub_right_comm]
  exact abs_sub _ _

theorem transfer (X : ℕ) :
    sift X (mixed X) + primes X (model X) =
    sift X (model X) + primes X (actual X) := by
  unfold sift primes
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  unfold mixed
  by_cases hp : m.Prime
  · simp [hp, (chosen_iff hm).mpr hp, add_comm]
  · simp [hp, mt (chosen_iff hm).mp hp]

theorem witness {X : ℕ} (h : 0 < primes X (actual X)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = X := by
  by_contra hno
  have hz : primes X (actual X) = 0 := by
    refine sum_eq_zero fun m hm => ?_
    have hw := mem_Ioo.mp (mem_filter.mp (mem_filter.mp hm).1).1
    by_cases hp : m.Prime
    · have hn : ¬(X-m).Prime :=
        fun hq => hno ⟨m,X-m,hp,hq,Nat.add_sub_of_le (by omega)⟩
      simp [hp,actual,hn]
    · simp [hp]
  exact (ne_of_gt h) hz

theorem ratio_nonneg (n : ℕ) : 0 ≤ oddPrimeFactorRatioProd n := by
  unfold oddPrimeFactorRatioProd
  apply prod_nonneg
  intro p hp
  have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2
  exact div_nonneg (by linarith) (by linarith)

theorem model_nonneg (X m : ℕ) : 0 ≤ model X m := by
  unfold model goldbachSingularSeries twinPrimeConstC2
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (ratio_nonneg X)) (ratio_nonneg m)
  · exact le_refl _

theorem mixed_nonneg (X m : ℕ) : 0 ≤ mixed X m := by
  unfold mixed
  split
  · unfold actual
    split
    · rename_i hp
      exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · exact le_refl _
  · exact model_nonneg X m

/-- Finite instances of the analytic estimates. This is a proposition,
not a proof of the distribution hypothesis. -/
structure SieveInputs (X : ℕ) : Prop where
  pos : 0 < unitMass X
  ordinary : error X (actual X) ≤ unitMass X / 100
  lower : ∀ a : ℕ → ℝ, (∀ m, 0 ≤ a m) →
    659/100 * unitMass X - error X a ≤ sift X a
  upper : sift X (model X) ≤ 693/100 * unitMass X
  reference : 99/100 * unitMass X ≤ primes X (model X)

theorem balance {X : ℕ} (s : SieveInputs X) :
    64/100 * unitMass X ≤ primes X (actual X) + discrepancy X := by
  linarith only [s.ordinary,s.lower (mixed X) (mixed_nonneg X),s.upper,s.reference,error_le X,transfer X]

theorem quantitative {X : ℕ} (s : SieveInputs X)
    (h : discrepancy X ≤ 3/5 * unitMass X) :
    unitMass X / 25 ≤ primes X (actual X) := by
  linarith only [balance s,h]

theorem goldbach_of_discrepancy {X : ℕ} (s : SieveInputs X)
    (h : discrepancy X < 16/25 * unitMass X) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = X := by
  apply witness
  linarith only [balance s,h]

theorem obstruction {X : ℕ} (s : SieveInputs X)
    (h : ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = X) :
    16/25 * unitMass X ≤ discrepancy X := by
  exact le_of_not_gt (fun ht => h (goldbach_of_discrepancy s ht))

theorem large_even
    (hs : ∃ N₀ : ℕ, ∀ N ≥ N₀, SieveInputs (2*N))
    (hc : ∃ N₁ : ℕ, ∀ N ≥ N₁, discrepancy (2*N) ≤ 3/5 * unitMass (2*N)) :
    ∃ N₂ : ℕ, ∀ N ≥ N₂, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=2*N := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := hc
  refine ⟨max a b,fun N hn => ?_⟩
  have s := ha N ((le_max_left _ _).trans hn)
  have h := hb N ((le_max_right _ _).trans hn)
  apply goldbach_of_discrepancy s
  linarith only [s.pos,h]

/-- Finite comparison with an arbitrary explicit lower sieve polynomial. -/
def poly (X : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ moduli X, if d ∣ m then w d else 0

def testSum (X : ℕ) (w a : ℕ → ℝ) : ℝ :=
  ∑ d ∈ moduli X, w d * block X d a

def gap (X : ℕ) (w : ℕ → ℝ) : ℝ :=
  sift X (model X) - testSum X w (model X)

def minorizes (X : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ m ∈ window X, poly X w m ≤ if X ≤ m.minFac ^ 12 then 1 else 0

theorem finite_swap (X : ℕ) (w a : ℕ → ℝ) :
    testSum X w a = ∑ m ∈ window X, poly X w m * a m := by
  unfold testSum block poly
  simp only [sum_filter, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro d _
  by_cases h : d ∣ m <;> simp [h]

theorem lower_of_minorant {X : ℕ} {w : ℕ → ℝ} (hw : minorizes X w)
    (a : ℕ → ℝ) (ha : ∀ m, 0 ≤ a m) : testSum X w a ≤ sift X a := by
  rw [finite_swap, sift, rough, sum_filter]
  refine sum_le_sum fun m hm => ?_
  have h := mul_le_mul_of_nonneg_right (hw m hm) (ha m)
  split <;> rename_i ht <;> simpa [ht] using h

theorem gap_nonneg {X : ℕ} {w : ℕ → ℝ} (hw : minorizes X w) : 0 ≤ gap X w :=
  sub_nonneg.mpr (lower_of_minorant hw _ (model_nonneg X))

/-- Only a single signed sum of the composite discrepancies is needed here. -/
theorem finite_signed {X : ℕ} {w : ℕ → ℝ} (hw : minorizes X w) :
    primes X (model X) - gap X w + (testSum X w (actual X) - testSum X w (model X))
      - testSum X w (omitted X) ≤ primes X (actual X) := by
  have he : testSum X w (mixed X) = testSum X w (actual X) - testSum X w (omitted X) := by
    simp only [testSum, block_split, mul_sub, sum_sub_distrib]
  unfold gap
  linarith only [lower_of_minorant hw _ (mixed_nonneg X),transfer X,he]

theorem finite_witness {X : ℕ} {w : ℕ → ℝ} (hw : minorizes X w)
    (h : testSum X w (omitted X) <
      primes X (model X) - gap X w + (testSum X w (actual X) - testSum X w (model X))) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=X :=
  witness (lt_of_lt_of_le (sub_pos.mpr h) (finite_signed hw))

theorem testSum_le {X : ℕ} {w : ℕ → ℝ} (hw : ∀ d ∈ moduli X, |w d| ≤ 1) :
    testSum X w (omitted X) ≤ discrepancy X := by
  refine sum_le_sum fun d hd => ?_
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw d hd)

/-- The two numerical constants for the dimension-one sieve at s = 4. -/
theorem lower_constant : (659:ℝ)/100 < 6 * Real.log 3 := by
  have h := artanh_sum_le_real_log (t := (1:ℝ)/2) (by norm_num) (by norm_num) 5
  rw [show ((1:ℝ)+1/2)/(1-1/2) = 3 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem log_two_lower : (69:ℝ)/100 < Real.log 2 := by
  have h := artanh_sum_le_real_log (t := (1:ℝ)/3) (by norm_num) (by norm_num) 2
  rw [show ((1:ℝ)+1/3)/(1-1/3) = 2 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem log_ratio {x : ℝ} (hx : 1 ≤ x) :
    Real.log x / (x+1) ≤ (1 - x⁻¹) / 2 := by
  have hx0 : 0 < x := by linarith
  have h1 : 0 < x+1 := by linarith
  have h0 : 0 ≤ (x-1)/(x+1) := div_nonneg (by linarith) h1.le
  have hlt : (x-1)/(x+1) < 1 := (div_lt_iff₀ h1).mpr (by linarith)
  have h := real_log_le_artanh_sum_add_tail h0 hlt 0
  have he : (1+(x-1)/(x+1))/(1-(x-1)/(x+1)) = x := by
    apply (div_eq_iff (by linarith : (1:ℝ)-(x-1)/(x+1) ≠ 0)).mpr
    field_simp
    ring
  rw [he] at h
  norm_num at h
  have hh : 1 - ((x-1)/(x+1))^2 = 4*x/(x+1)^2 := by
    field_simp [h1.ne']
    ring
  apply (div_le_iff₀ h1).mpr
  apply h.trans
  apply le_of_eq
  rw [hh]
  field_simp [h1.ne',hx0.ne']
  ring

theorem upper_constant :
    6 * (1 + ∫ x in (1:ℝ)..2, Real.log x / (x+1)) < (693:ℝ)/100 := by
  have hl : IntervalIntegrable (fun x : ℝ => Real.log x / (x+1))
      MeasureTheory.volume 1 2 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact (Real.continuousOn_log.mono (by intro x hx; simp; linarith [hx.1])).div
      (continuousOn_id.add continuousOn_const) (by intro x hx; dsimp; linarith [hx.1])
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume 1 2 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact continuousOn_id.inv₀ (by intro x hx; dsimp;linarith [hx.1])
  have ho : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume 1 2 :=
    intervalIntegrable_const
  have hm := intervalIntegral.integral_mono_on (by norm_num : (1:ℝ) ≤ 2) hl
    ((ho.sub hi).div_const 2) (fun x hx => log_ratio hx.1)
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub ho hi,
      intervalIntegral.integral_const,integral_inv_of_pos (by norm_num) (by norm_num)] at hm
  norm_num at hm
  linarith [log_two_lower]

end
end GoldbachZfcReduction.CyclicComparison
