import Paper7ShortTransfer
import ShortGlobal
import Paper7Davenport
import Paper7Joint
import IntervalGram
import Paper7Laplace
import Paper7PresievedKernel

/- Paper 7, Theorem 1.5 (`thm:short-interval`), Clauses (i), (ii), (iii):
   1. Clause (i): Disjoint short-interval block partition `blockB` / `compBlockB`
      with exact convolution coverage of `-S_{2, 1}^{stat}(X)` across `X ∈ [X₀, X₀ + H]`
      (`short_interval_block_partition_formula`), short-interval `L^2` variance deduction
      from `Paper7ShortTransfer.improved` (`short_interval_S21_variance_from_fejer`),
      exact static composite-excess identity `comp X = R X - powers X - S2 X 1 (X - 2)`,
      simultaneous short-interval almost-all theorem (`short_interval_simultaneous_almost_all`),
      and exact Pell enclosure of the zero-density critical root
      `θ_* = (√28225 - 71) / 504 < 32593 / 169344 < 7 / 36` (`pell_theta_star_enclosure`).
   2. Clause (ii): `X`-independent odd Selberg pre-sieve `oddSelbergPresieve` (`2 ∤ u`)
      and complete unconditional ZFC proof of uniform `S_1^{W_2^+}(X; Y_δ) = S(X) X + O_A(X/(log X)^A)`
      across all even `X ∈ [X₀, 2 X₀]` (`uniform_odd_presieved_S1_dyadic`), `z`-rough Parseval
      `log X₀` energy saving (`z_rough_parseval_energy_saving`, `z_rough_presieved_K_UVY_energy_saving`),
      and GRH sub-linear short-interval Chebyshev exceptional bound
      (`grh_presieved_short_interval_chebyshev`).
   3. Clause (iii): Arbitrary-power `(r, 1)`-split shifted Moebius short-interval decoherence
      (`r1_shifted_mobius_short_interval_decoherence`, `eq:r1-short-interval-decoherence`)
      from `IntervalGram.short_interval`, and complete unconditional ZFC proof of the
      dyadic-average-to-Laplace-Twin-Chowla converse implication (`Paper 7`, line 228 & line 396,
      `dyadic_dubner_implies_laplace_twin_chowla`) from `Paper7Laplace.laplace_square`. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace GoldbachZfcReduction.Paper7ShortInterval
noncomputable section
open Finset Filter Real ArithmeticFunction
open Paper7Cut WeightedPan LevelHalf BadModulus ProgressionBridge
open UniformTransfer SquareScales SquareCoordinates SquareMain LogMoment
open CompositeExcess Paper7Series ShortBoxes ShortProjection Paper7ShortTransfer
open VaughanDivisors (hpos hmono)
open DivisorTail (tau)
open OddProgressions Paper7VaughanMu Paper7PartICop PresievedFormula Paper7Square
open Paper7PresievedKernel
open scoped ArithmeticFunction Classical Topology

/- ### 1. Clause (i): Block-Partition Coverage, Short-Interval Variance, and Pell Threshold -/

def blockB (H M j : ℕ) : Finset ℕ :=
  (Icc 1 M).filter (fun n => j * H < n ∧ n ≤ (j + 1) * H)

def compBlockB (X₀ H j : ℕ) : Finset ℕ :=
  (Icc 2 (X₀ + H)).filter (fun m => X₀ ≤ m + (j + 1) * H ∧ m + j * H < X₀ + H)

/-- Pairwise disjointness of the `H`-blocks `blockB H M j` (`Paper 7`, Proof of Theorem 1.5(i), line 380). -/
theorem blockB_pairwise_disjoint (H M : ℕ) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (blockB H M j₁) (blockB H M j₂) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  obtain ⟨_, hl1, hu1⟩ := mem_filter.mp h1
  obtain ⟨_, hl2, hu2⟩ := mem_filter.mp h2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (j₁ + 1) * H ≤ j₂ * H := Nat.mul_le_mul_right H hlt
    omega
  · have hle : (j₂ + 1) * H ≤ j₁ * H := Nat.mul_le_mul_right H hgt
    omega

/-- Each complementary block `compBlockB X₀ H j` has cardinality at most `2 * H` (`Paper 7`, line 380). -/
theorem compBlockB_card_le (X₀ H j : ℕ) :
    (compBlockB X₀ H j).card ≤ 2 * H := by
  have hcard : (compBlockB X₀ H j).card ≤ (Ico X₀ (X₀ + 2 * H)).card := by
    refine card_le_card_of_injOn (fun m => m + (j + 1) * H) ?_ ?_
    · intro m hm
      obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hm
      rw [mem_Ico]
      refine ⟨hlo, ?_⟩
      calc m + (j + 1) * H = (m + j * H) + H := by ring
        _ < (X₀ + H) + H := Nat.add_lt_add_right hhi H
        _ = X₀ + 2 * H := by ring
    · intro m₁ _ m₂ _ heq
      exact Nat.add_right_cancel heq
  simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using hcard

/-- Exact short-interval block-partition decomposition of `-S_{2, 1}^{stat}(X)` across all
    `X ∈ [X₀, X₀ + H]` (`Paper 7`, Proof of Theorem 1.5(i), line 380). -/
theorem short_interval_block_partition_formula {X₀ H X : ℕ}
    (hH : 0 < H) (hx2 : 2 ≤ X) (hX : X ∈ Icc X₀ (X₀ + H)) :
    -S2 X 1 (X - 2) =
      ∑ j ∈ range ((X₀ + H) / H + 1),
        output (blockB H (X₀ + H) j) (compBlockB X₀ H j)
          vonMangoldt Paper7ShortTransfer.coeff X := by
  obtain ⟨hX_lo, hX_hi⟩ := mem_Icc.mp hX
  rw [← Paper7ShortTransfer.static_formula hx2 hX_hi]
  let K1 := (X₀ + H) / H + 1
  have hcover : (range K1).biUnion (blockB H (X₀ + H)) = Icc 1 (X₀ + H) := by
    ext n
    simp only [mem_biUnion, mem_range, blockB, mem_filter]
    constructor
    · rintro ⟨_, _, hn, _⟩; exact hn
    · intro hn
      obtain ⟨hn1, hnM⟩ := mem_Icc.mp hn
      let j := (n - 1) / H
      have hj_lt : j < K1 := by
        dsimp only [j, K1]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      have hdiv_lt : (n - 1) < (j + 1) * H := by
        dsimp only [j]
        rw [mul_comm ( _ + 1) H]
        exact Nat.lt_mul_div_succ (n - 1) hH
      have hdiv_le : j * H ≤ n - 1 := by
        dsimp only [j]
        rw [mul_comm]
        exact Nat.mul_div_le (n - 1) H
      exact ⟨j, hj_lt, hn, by omega, by omega⟩
  have hpdisj : Set.PairwiseDisjoint (↑(range K1) : Set ℕ) (blockB H (X₀ + H)) := by
    intro j₁ _ j₂ _ hne
    exact blockB_pairwise_disjoint H (X₀ + H) hne
  unfold output
  rw [← hcover, sum_biUnion hpdisj]
  refine sum_congr rfl fun j _ => sum_congr rfl fun n hn => ?_
  obtain ⟨_, hnj_lo, hnj_hi⟩ := mem_filter.mp hn
  congr 1
  symm
  refine sum_subset (filter_subset _ _) fun m hm hnot => ?_
  rw [compBlockB, mem_filter] at hnot
  by_cases heq : X = n + m
  · exfalso
    apply hnot
    refine ⟨hm, ?_, ?_⟩
    · calc X₀ ≤ X := hX_lo
        _ = n + m := heq
        _ ≤ (j + 1) * H + m := Nat.add_le_add_right hnj_hi m
        _ = m + (j + 1) * H := Nat.add_comm _ _
    · calc m + j * H = j * H + m := Nat.add_comm _ _
        _ < n + m := Nat.add_lt_add_right hnj_lo m
        _ = X := heq.symm
        _ ≤ X₀ + H := hX_hi
  · exact if_neg heq

/-- Deduction of the short-interval `S_{2, 1}^{stat}` variance bound (`eq:I1-ZFC-L2`, second bound)
    from `Paper7ShortTransfer.improved` and `ShortGlobal.budget` under a local `(2H)^{-1}`-tube
    supremum bound `supremum X₀ H ≤ C₀ * H * X₀ / (log X₀)^(A + 2)`. -/
theorem short_interval_S21_variance_from_fejer {X₀ H : ℕ} {A C₀ : ℝ}
    (hx2 : 2 ≤ X₀) (hl : 1 ≤ Real.log X₀) (hH1 : 1 ≤ H) (hHX : H ≤ X₀)
    (hC₀ : 0 ≤ C₀)
    (hsup : Paper7ShortTransfer.supremum X₀ H ≤
      C₀ * (H : ℝ) * (X₀ : ℝ) / (Real.log X₀) ^ (A + 2)) :
    (∑ h ∈ Icc 0 H, |S2 (X₀ + h) 1 (X₀ + h - 2)| ^ 2) ≤
      16 * C₀ * (H : ℝ) * (X₀ : ℝ) ^ 2 / (Real.log X₀) ^ A := by
  have hlog_pos : 0 < Real.log X₀ := by linarith
  have _ := hC₀
  have hLA := Real.rpow_pos_of_pos hlog_pos A
  have hXp : (0 : ℝ) < X₀ := by exact_mod_cast (show 0 < X₀ by omega)
  have himp := Paper7ShortTransfer.improved hx2 (by omega : 0 < H)
  have hbud : (∑ n ∈ Icc 1 (X₀ + H), (vonMangoldt n) ^ 2) ≤
      8 * (X₀ : ℝ) * (Real.log X₀) ^ 2 := by
    have hb0 := ShortGlobal.budget (X₀ + H)
    have hle2 : ((X₀ + H : ℕ) : ℝ) ≤ 2 * (X₀ : ℝ) := by
      push_cast; linarith [show (H : ℝ) ≤ X₀ by exact_mod_cast hHX]
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_sum : Real.log ((X₀ + H : ℕ) : ℝ) ≤ 2 * Real.log X₀ := by
      calc Real.log ((X₀ + H : ℕ) : ℝ)
          ≤ Real.log (2 * (X₀ : ℝ)) := Real.log_le_log (by positivity) hle2
        _ = Real.log 2 + Real.log X₀ := Real.log_mul two_ne_zero hXp.ne'
        _ ≤ 2 * Real.log X₀ := by linarith
    have hlog_nn : 0 ≤ Real.log ((X₀ + H : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ X₀ + H by omega))
    calc (∑ n ∈ Icc 1 (X₀ + H), (vonMangoldt n) ^ 2)
        ≤ ((X₀ + H : ℕ) : ℝ) * (Real.log ((X₀ + H : ℕ) : ℝ)) ^ 2 := hb0
      _ ≤ (2 * (X₀ : ℝ)) * (2 * Real.log X₀) ^ 2 :=
          mul_le_mul hle2 (pow_le_pow_left₀ hlog_nn hlog_sum 2) (sq_nonneg _) (by positivity)
      _ = 8 * (X₀ : ℝ) * (Real.log X₀) ^ 2 := by ring
  obtain ⟨_, _, _, hsup_nn, _⟩ := Paper7ShortTransfer.peak (X := X₀) (by omega : 0 < H)
  have hpow : (Real.log X₀) ^ (A + 2) = (Real.log X₀) ^ A * (Real.log X₀) ^ 2 := by
    rw [Real.rpow_add hlog_pos, Real.rpow_two]
  calc (∑ h ∈ Icc 0 H, |S2 (X₀ + h) 1 (X₀ + h - 2)| ^ 2)
      ≤ 2 * (∑ n ∈ Icc 1 (X₀ + H), (vonMangoldt n) ^ 2) *
          Paper7ShortTransfer.supremum X₀ H := himp
    _ ≤ 2 * (8 * (X₀ : ℝ) * (Real.log X₀) ^ 2) *
          (C₀ * (H : ℝ) * (X₀ : ℝ) / (Real.log X₀) ^ (A + 2)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hbud zero_le_two) hsup hsup_nn (by positivity)
    _ = 16 * C₀ * (H : ℝ) * (X₀ : ℝ) ^ 2 / (Real.log X₀) ^ A := by
        rw [hpow]; field_simp [hLA.ne', hlog_pos.ne']; ring

/-- Exact static composite-excess decomposition (`Paper 7`, `eq:composite-excess`):
    `comp X = R X - powers X - S2 X 1 (X - 2)` for every `X : ℕ`. -/
theorem comp_static_identity (X : ℕ) :
    comp X = R X - powers X - S2 X 1 (X - 2) := by
  have hs2 : S2 X 1 (X - 2) = ∑ n ∈ Icc 1 (X - 2), vonMangoldt n * weight (X - n) := by
    unfold S2
    have hf : (Icc 1 (X - 2)).filter (fun n => Nat.ModEq 1 n X) = Icc 1 (X - 2) := by
      ext n; simp [Nat.modEq_one]
    rw [hf]
    exact sum_congr rfl fun n _ => by rw [Nat.div_one]
  rw [remove_end, powers, comp, sum_filter, hs2, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨_, hn2⟩ := mem_Icc.mp hn
  have hm2 : 2 ≤ X - n := by omega
  by_cases hp : (X - n).Prime
  · rw [if_neg (not_not.mpr hp), bad, if_pos hp.squarefree,
      vonMangoldt_apply_prime hp, weight, moebius_apply_prime hp]
    push_cast; ring
  · rw [if_pos hp, weight]
    by_cases hsf : Squarefree (X - n)
    · have hnpp : ¬ IsPrimePow (X - n) := fun hpp =>
        hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsf, hpp⟩)
      rw [bad, if_pos hsf, vonMangoldt_eq_zero_iff.mpr hnpp]
      ring
    · rw [bad, if_neg hsf]; ring

/-- General finite-set Chebyshev / Markov inequality for `L^2` variance sums. -/
theorem chebyshev_finset_card_bound (S : Finset ℕ) (g : ℕ → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ((S.filter (fun X => τ ≤ |g X|)).card : ℝ) ≤ (∑ X ∈ S, (g X) ^ 2) / τ ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hτ)]
  calc ((S.filter (fun X => τ ≤ |g X|)).card : ℝ) * τ ^ 2
      = ∑ _X ∈ S.filter (fun X => τ ≤ |g X|), τ ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ X ∈ S.filter (fun X => τ ≤ |g X|), (g X) ^ 2 := by
        refine sum_le_sum fun X hX => ?_
        rw [← sq_abs (g X)]
        exact pow_le_pow_left₀ hτ.le (mem_filter.mp hX).2 2
    _ ≤ ∑ X ∈ S, (g X) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

/-- Simultaneous short-interval almost-all deduction (`Paper 7`, Theorem 1.5(i), line 214):
    combining short-interval `L^2` variance bounds on `S_{2, 1}^{stat}(X)` and `R(X) - S(X) X`
    with unconditional ZFC Bombieri-Vinogradov (`Paper7SingleInput.estimates` +
    `OddProgressions.unconditional_progressions`) shows that all but `O(H / (log X₀)^A)` even
    integers `X ∈ [X₀, X₀ + H]` simultaneously satisfy `|S_{2, 1}^{stat}(X)| ≤ ε X`,
    `|∑_{2 ≤ e ≤ E_*} S_{2, e}^{stat}(X)| ≤ ε X`, and `|comp X - X S(X)| ≤ ε X S(X)`. -/
theorem short_interval_simultaneous_almost_all {A ε : ℝ} (ha : 0 < A) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X₀ : ℕ in atTop,
      ∀ (H : ℕ) (C₁ C₂ : ℝ), 1 ≤ H → H ≤ X₀ → 0 ≤ C₁ → 0 ≤ C₂ →
        (∑ X ∈ (Icc X₀ (X₀ + H)).filter Even, (S2 X 1 (X - 2)) ^ 2 ≤
          C₁ * (H : ℝ) * (X₀ : ℝ) ^ 2 / (Real.log X₀) ^ A) →
        (∑ X ∈ (Icc X₀ (X₀ + H)).filter Even, (R X - (X : ℝ) * singular X) ^ 2 ≤
          C₂ * (H : ℝ) * (X₀ : ℝ) ^ 2 / (Real.log X₀) ^ A) →
        ((((Icc X₀ (X₀ + H)).filter Even).filter (fun X =>
          ¬ (|S2 X 1 (X - 2)| ≤ ε * (X : ℝ) ∧
             |∑ e ∈ Icc 2 (dual X ⌊cap X (A + 2)⌋₊), S2 X e (X - 2)| ≤ ε * (X : ℝ) ∧
             |comp X - (X : ℝ) * singular X| ≤ ε * (X : ℝ) * singular X))).card : ℝ) ≤
          K * (C₁ + C₂ + 1) * (H : ℝ) / (Real.log X₀) ^ A := by
  obtain ⟨B, C, J, hB, hC, hJ, hest⟩ :=
    Paper7SingleInput.estimates OddProgressions.unconditional_progressions
      (A := A + 2) (by linarith)
  refine ⟨36 / ε ^ 2, by positivity, ?_⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hest
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (QuarterRange.range (A := A + 2) (by linarith))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (absorb (A + 2))
  have hlog_big := ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (max 2 ((6 * (4 * B + 4 * C + 11 + J)) / ε))))
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp hlog_big
  filter_upwards [eventually_ge_atTop (max (max N₁ N₂) (max N₃ N₄))]
    with X₀ hX₀_ge H C₁ C₂ _ _ _ _ hL2_S hL2_R
  have hge1 : N₁ ≤ X₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hX₀_ge)
  have hge2 : N₂ ≤ X₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hX₀_ge)
  have hge3 : N₃ ≤ X₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hX₀_ge)
  have hge4 : N₄ ≤ X₀ := (le_max_right _ _).trans ((le_max_right _ _).trans hX₀_ge)
  have hl0_2 : (2 : ℝ) ≤ Real.log X₀ := (le_max_left _ _).trans (hN₄ X₀ hge4)
  have hl0_pos : 0 < Real.log X₀ := by linarith
  have hLA0 := Real.rpow_pos_of_pos hl0_pos A
  have hX0_pos : (0 : ℝ) < X₀ := by
    have h9 := (hN₃ X₀ hge3).1
    exact_mod_cast (show 0 < X₀ by omega)
  let I_ev := (Icc X₀ (X₀ + H)).filter Even
  let τ : ℝ := (ε / 6) * (X₀ : ℝ)
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  let Bad₁ := I_ev.filter (fun X => τ ≤ |S2 X 1 (X - 2)|)
  let Bad₂ := I_ev.filter (fun X => τ ≤ |R X - (X : ℝ) * singular X|)
  have hsub_bad : I_ev.filter (fun X =>
      ¬ (|S2 X 1 (X - 2)| ≤ ε * (X : ℝ) ∧
         |∑ e ∈ Icc 2 (dual X ⌊cap X (A + 2)⌋₊), S2 X e (X - 2)| ≤ ε * (X : ℝ) ∧
         |comp X - (X : ℝ) * singular X| ≤ ε * (X : ℝ) * singular X)) ⊆
      Bad₁ ∪ Bad₂ := by
    intro X hX_mem
    obtain ⟨hIev, hnot_good⟩ := mem_filter.mp hX_mem
    obtain ⟨hIcc, hev⟩ := mem_filter.mp hIev
    obtain ⟨hXX0, _⟩ := mem_Icc.mp hIcc
    by_contra hnot_u
    rw [mem_union, not_or] at hnot_u
    obtain ⟨hn1, hn2⟩ := hnot_u
    have hlt1 : |S2 X 1 (X - 2)| < τ := by
      by_contra hge; exact hn1 (mem_filter.mpr ⟨hIev, not_lt.mp hge⟩)
    have hlt2 : |R X - (X : ℝ) * singular X| < τ := by
      by_contra hge; exact hn2 (mem_filter.mpr ⟨hIev, not_lt.mp hge⟩)
    have hX0_le_X : (X₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXX0
    have hτ_le : τ ≤ (ε / 6) * (X : ℝ) :=
      mul_le_mul_of_nonneg_left hX0_le_X (by positivity)
    have hXp : (0 : ℝ) < X := lt_of_lt_of_le hX0_pos hX0_le_X
    -- Deterministic smallness of `scale X (A + 2)` and `powers X`
    obtain ⟨h9X, hlX, hcostX⟩ := hN₃ X (hge3.trans hXX0)
    have hlogX_ge : (6 * (4 * B + 4 * C + 11 + J)) / ε ≤ Real.log X :=
      ((le_max_right _ _).trans (hN₄ X₀ hge4)).trans
        (Real.log_le_log hX0_pos hX0_le_X)
    have hlogX_pos : 0 < Real.log X := by linarith
    have hsc_small : (4 * B + 4 * C + 11 + J) * scale X (A + 2) ≤ (ε / 6) * (X : ℝ) := by
      unfold scale
      have hLA2 := Real.rpow_pos_of_pos hlogX_pos (A + 2)
      rw [mul_div_assoc', div_le_iff₀ hLA2]
      have hlog1_le : Real.log X ≤ (Real.log X) ^ (A + 2) := by
        conv_lhs => rw [← Real.rpow_one (Real.log X)]
        exact Real.rpow_le_rpow_of_exponent_le hlX (by linarith)
      have hmul_eps : 6 * (4 * B + 4 * C + 11 + J) ≤ ε * Real.log X := by
        rw [mul_comm ε]; exact (div_le_iff₀ hε).mp hlogX_ge
      have h1 : (4 * B + 4 * C + 11 + J) * (X : ℝ) ≤ ((ε / 6) * (X : ℝ)) * Real.log X := by
        nlinarith [hXp]
      exact h1.trans (mul_le_mul_of_nonneg_left hlog1_le (by positivity))
    have hpow_le : |powers X| ≤ (ε / 6) * (X : ℝ) := by
      have hp_sc : |powers X| ≤ scale X (A + 2) := by
        have hsc0 := (small_costs hlX (Nat.zero_le _)).2.1.trans hcostX
        simp only [Nat.cast_zero, zero_mul, add_zero] at hsc0
        exact (SquareTransfer.power_abs (by omega : 1 ≤ X)).trans hsc0
      have hsc_nn : 0 ≤ scale X (A + 2) := by unfold scale; positivity
      have h1_le : 1 * scale X (A + 2) ≤ (4 * B + 4 * C + 11 + J) * scale X (A + 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hsc_nn
      linarith
    -- First conclusion: `|S2 X 1 (X - 2)| ≤ ε * X`
    have hc1 : |S2 X 1 (X - 2)| ≤ ε * (X : ℝ) := by
      have : (ε / 6) * (X : ℝ) ≤ ε * (X : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hXp.le
      linarith
    -- Third conclusion: `|comp X - X * singular X| ≤ ε * X * singular X`
    have hc3 : |comp X - (X : ℝ) * singular X| ≤ ε * (X : ℝ) * singular X := by
      have hrew : comp X - (X : ℝ) * singular X =
          (R X - (X : ℝ) * singular X) - S2 X 1 (X - 2) - powers X := by
        rw [comp_static_identity]; ring
      rw [hrew]
      have htri : |(R X - (X : ℝ) * singular X) - S2 X 1 (X - 2) - powers X| ≤
          |R X - (X : ℝ) * singular X| + |S2 X 1 (X - 2)| + |powers X| :=
        (abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)
      have hsing1 : 1 ≤ singular X := Paper7Series.positive X
      have h1_mul : ε * (X : ℝ) ≤ ε * (X : ℝ) * singular X :=
        le_mul_of_one_le_right (by positivity) hsing1
      linarith
    -- Second conclusion: `|∑_{2 ≤ e ≤ E_*} S2 X e (X - 2)| ≤ ε * X`
    have hc2 : |∑ e ∈ Icc 2 (dual X ⌊cap X (A + 2)⌋₊), S2 X e (X - 2)| ≤ ε * (X : ℝ) := by
      obtain ⟨_, _, _, hqr1, hqr2, hqr_fn⟩ := hN₂ X (hge2.trans hXX0)
      have hroot_cap : root X (1 / 4) ≤ cap X (A + 2) := hqr1.trans hqr2
      obtain ⟨_, hy_sq, _⟩ := hqr_fn (cap X (A + 2)) hroot_cap le_rfl
      have hsq3 : 3 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega : 3 * 3 ≤ X)
      have hsq_mul : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
      have hden3 : ⌊cap X (A + 2)⌋₊ + 3 ≤ X := by nlinarith only [hsq3, hsq_mul, hy_sq]
      have hden_le : ⌊cap X (A + 2)⌋₊ + 1 ≤ X - 2 := by omega
      have hdual1 : 1 ≤ dual X ⌊cap X (A + 2)⌋₊ :=
        (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by simpa only [one_mul] using hden_le)
      have hest_X := ((hN₁ X (hge1.trans hXX0) hev).2 (cap X (A + 2)) hroot_cap le_rfl).2.2.2.2.1
      have hsig_split : signedSum X ⌊cap X (A + 2)⌋₊ =
          S2 X 1 (X - 2) + ∑ e ∈ Icc 2 (dual X ⌊cap X (A + 2)⌋₊), S2 X e (X - 2) := by
        unfold signedSum
        have hI : Icc 1 (dual X ⌊cap X (A + 2)⌋₊) = insert 1 (Icc 2 (dual X ⌊cap X (A + 2)⌋₊)) := by
          ext e; simp only [mem_Icc, mem_insert]; omega
        rw [hI, sum_insert (by simp)]
      have hdiff_e2 : (∑ e ∈ Icc 2 (dual X ⌊cap X (A + 2)⌋₊), S2 X e (X - 2)) =
          (R X - (X : ℝ) * singular X) -
            (R X - ((X : ℝ) * singular X + signedSum X ⌊cap X (A + 2)⌋₊)) -
            S2 X 1 (X - 2) := by
        rw [hsig_split]; ring
      rw [hdiff_e2]
      have htri2 : |(R X - (X : ℝ) * singular X) -
            (R X - ((X : ℝ) * singular X + signedSum X ⌊cap X (A + 2)⌋₊)) -
            S2 X 1 (X - 2)| ≤
          |R X - (X : ℝ) * singular X| +
            |R X - ((X : ℝ) * singular X + signedSum X ⌊cap X (A + 2)⌋₊)| +
            |S2 X 1 (X - 2)| :=
        (abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)
      have hest_le : |R X - ((X : ℝ) * singular X + signedSum X ⌊cap X (A + 2)⌋₊)| ≤
          (ε / 6) * (X : ℝ) := by
        have hsc_nn : 0 ≤ scale X (A + 2) := by unfold scale; positivity
        exact hest_X.trans ((mul_le_mul_of_nonneg_right (by linarith) hsc_nn).trans hsc_small)
      linarith
    exact hnot_good ⟨hc1, hc2, hc3⟩
  have hch1 := chebyshev_finset_card_bound I_ev (fun X => S2 X 1 (X - 2)) hτ_pos
  have hch2 := chebyshev_finset_card_bound I_ev (fun X => R X - (X : ℝ) * singular X) hτ_pos
  have hcard_u : (((I_ev.filter (fun X =>
      ¬ (|S2 X 1 (X - 2)| ≤ ε * (X : ℝ) ∧
         |∑ e ∈ Icc 2 (dual X ⌊cap X (A + 2)⌋₊), S2 X e (X - 2)| ≤ ε * (X : ℝ) ∧
         |comp X - (X : ℝ) * singular X| ≤ ε * (X : ℝ) * singular X))).card : ℕ) : ℝ) ≤
      (Bad₁.card : ℝ) + (Bad₂.card : ℝ) := by
    exact_mod_cast (card_le_card hsub_bad).trans (card_union_le Bad₁ Bad₂)
  have hb1 : (Bad₁.card : ℝ) ≤ (36 / ε ^ 2) * C₁ * (H : ℝ) / (Real.log X₀) ^ A := by
    refine hch1.trans ?_
    calc (∑ X ∈ I_ev, (S2 X 1 (X - 2)) ^ 2) / τ ^ 2
        ≤ (C₁ * (H : ℝ) * (X₀ : ℝ) ^ 2 / (Real.log X₀) ^ A) / τ ^ 2 :=
          div_le_div_of_nonneg_right hL2_S (sq_nonneg τ)
      _ = (36 / ε ^ 2) * C₁ * (H : ℝ) / (Real.log X₀) ^ A := by
          dsimp [τ]; field_simp [hε.ne', hX0_pos.ne', hLA0.ne']; ring
  have hb2 : (Bad₂.card : ℝ) ≤ (36 / ε ^ 2) * C₂ * (H : ℝ) / (Real.log X₀) ^ A := by
    refine hch2.trans ?_
    calc (∑ X ∈ I_ev, (R X - (X : ℝ) * singular X) ^ 2) / τ ^ 2
        ≤ (C₂ * (H : ℝ) * (X₀ : ℝ) ^ 2 / (Real.log X₀) ^ A) / τ ^ 2 :=
          div_le_div_of_nonneg_right hL2_R (sq_nonneg τ)
      _ = (36 / ε ^ 2) * C₂ * (H : ℝ) / (Real.log X₀) ^ A := by
          dsimp [τ]; field_simp [hε.ne', hX0_pos.ne', hLA0.ne']; ring
  have hextra : 0 ≤ (36 / ε ^ 2) * 1 * (H : ℝ) / (Real.log X₀) ^ A := by positivity
  calc (((I_ev.filter _).card : ℕ) : ℝ)
      ≤ (Bad₁.card : ℝ) + (Bad₂.card : ℝ) := hcard_u
    _ ≤ (36 / ε ^ 2) * C₁ * (H : ℝ) / (Real.log X₀) ^ A +
          (36 / ε ^ 2) * C₂ * (H : ℝ) / (Real.log X₀) ^ A +
          (36 / ε ^ 2) * 1 * (H : ℝ) / (Real.log X₀) ^ A := by linarith
    _ = (36 / ε ^ 2) * (C₁ + C₂ + 1) * (H : ℝ) / (Real.log X₀) ^ A := by ring

/-- Exact Pell identity `56449^2 - 336^2 * 28225 = 1`, quadratic root equation
    `252 * θ_*^2 + 71 * θ_* - 23 = 0`, and strict rational enclosure
    `97 / 504 < θ_* < 32593 / 169344 < 7 / 36` for the two-parameter zero-density
    threshold `θ_* = (√28225 - 71) / 504` (`Paper 7`, Proof of Theorem 1.5(i), line 388). -/
theorem pell_theta_star_enclosure :
    let θ_star : ℝ := (Real.sqrt 28225 - 71) / 504
    (56449 : ℤ) ^ 2 - (336 : ℤ) ^ 2 * 28225 = 1 ∧
    252 * θ_star ^ 2 + 71 * θ_star - 23 = 0 ∧
    (97 / 504 : ℝ) < θ_star ∧
    θ_star < (32593 / 169344 : ℝ) ∧
    (32593 / 169344 : ℝ) < (7 / 36 : ℝ) := by
  intro θ_star
  have hsq : (Real.sqrt 28225) ^ 2 = 28225 := Real.sq_sqrt (by norm_num)
  have hlo : (168 : ℝ) < Real.sqrt 28225 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 168)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 28225 < (56449 / 336 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 56449 / 336)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by norm_num, ?_, ?_, ?_, by norm_num⟩
  · dsimp only [θ_star]
    calc 252 * ((Real.sqrt 28225 - 71) / 504) ^ 2 + 71 * ((Real.sqrt 28225 - 71) / 504) - 23
        = ((Real.sqrt 28225) ^ 2 - 28225) / 1008 := by ring
      _ = 0 := by rw [hsq]; norm_num
  · dsimp only [θ_star]; linarith
  · dsimp only [θ_star]; linarith

/- ### 2. Clause (ii): `X`-Independent Odd Selberg Pre-Sieve `W_2^+` and `z`-Rough Parseval Saving -/

def oddIndicator (ρ : ℕ → ℝ) (u : ℕ) : ℝ :=
  if ¬ (2 ∣ u) ∧ Squarefree u then ρ u else 0

def oddSelbergPresieve (T₀ : ℕ) (ρ : ℕ → ℝ) (m : ℕ) : ℝ :=
  boundedSqPresieve T₀ (oddIndicator ρ) m

/-- For the odd Selberg pre-sieve `W_2^+`, every even divisor `2 ∣ r` has `selbergLambda = 0`
    (`Paper 7`, Theorem 1.5 preamble, line 207). -/
theorem oddSelbergLambda_even_eq_zero (T₀ : ℕ) (ρ : ℕ → ℝ) {r : ℕ} (he : 2 ∣ r) :
    selbergLambda T₀ (oddIndicator ρ) r = 0 := by
  unfold selbergLambda
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨_, hlcm⟩ := mem_filter.mp hp
  have hdvd : 2 ∣ p.1 * p.2 :=
    dvd_trans (hlcm ▸ he) (Nat.lcm_dvd_mul p.1 p.2)
  rcases Nat.prime_two.dvd_mul.mp hdvd with h1 | h2
  · rw [show oddIndicator ρ p.1 = 0 by unfold oddIndicator; exact if_neg (fun h => h.1 h1), zero_mul]
  · rw [show oddIndicator ρ p.2 = 0 by unfold oddIndicator; exact if_neg (fun h => h.1 h2), mul_zero]

/-- Whenever `¬ Nat.Coprime r X` (e.g. `r` shares an odd prime factor `p₀` with even `X`),
    `localFactor X (Nat.lcm d r) = 0` and `|prog X (Nat.lcm d r) 1| ≤ (log X)^2`
    (`Paper 7`, Proof of Theorem 1.5, line 374). -/
theorem noncoprime_progression_prime_sum_le {X d r : ℕ}
    (hx1 : 1 ≤ X) (hl : 1 ≤ Real.log X) (hnc : ¬ Nat.Coprime r X) :
    localFactor X (Nat.lcm d r) = 0 ∧
    |prog X (Nat.lcm d r) 1| ≤ (Real.log X) ^ 2 := by
  have hnc_lcm : ¬ Nat.Coprime (Nat.lcm d r) X := fun hc =>
    hnc (hc.of_dvd_left (Nat.dvd_lcm_right d r))
  refine ⟨by unfold localFactor; rw [if_neg hnc_lcm], ?_⟩
  exact (BadModulus.prog_nonunit hx1 hnc_lcm 1).trans (by nlinarith only [hl])

/-- Complete unconditional ZFC proof of uniform `S_1^{W_2^+}(X; Y_δ) = S(X) X + O_A(X / (log X)^A)`
    for the `X`-independent odd Selberg pre-sieve `W_2^+` across ALL even `X ∈ [X₀, 2 X₀]`
    and all `0 < δ < 1/4` (`Paper 7`, Theorem 1.5 preamble & line 374). -/
theorem uniform_odd_presieved_S1_dyadic {δ A : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X₀ : ℕ in atTop,
      ∀ ρ : ℕ → ℝ,
        ρ 1 = 1 →
        (∀ u ∈ Icc 1 (presieveCut X₀ δ), |ρ u| ≤ 1) →
        ∀ X ∈ Icc X₀ (2 * X₀), Even X →
          |S1Presieved X (yDelta X δ A) (oddSelbergPresieve (presieveCut X₀ δ) ρ) -
            (X : ℝ) * singular X| ≤ K * scale X A := by
  let B₁ : ℝ := 4 * A + 120
  let η : ℝ := (1 / 2 - 2 * δ) / 2
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨K₁, hK₁, hS1⟩ := SiegelEnd.four .small A ha
  obtain ⟨M, hM, hplain⟩ := plain_uniform_any_eta hη (A := A + 7) (by linarith)
  obtain ⟨B_bv, hB_bv, hbv⟩ := odd_family_bv (b := 2 * A + 68) (by linarith)
  let C_cs : ℝ := √(5 * (2 : ℝ) ^ 64 * B_bv)
  refine ⟨K₁ + 2304 * M + C_cs + 3 * (2 : ℝ) ^ 8 + 1, by positivity, ?_⟩
  have hT_ge1 := ((tendsto_rpow_atTop (show (0 : ℝ) < δ / 2 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hY_lo : ∀ᶠ X : ℕ in atTop, root X (1 / 4) ≤ (yDeltaGen X δ B₁ : ℝ) := by
    have hexp : 0 < (1 / 4 - δ) / 2 := by linarith
    have hr_big := ((tendsto_rpow_atTop hexp).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
    filter_upwards [margin B₁ ((1 / 4 - δ) / 2) hexp, hr_big, eventually_ge_atTop 2]
      with X hm _ hx
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
    have hl := Real.log_pos h1
    have hdiv : 2 * root X (1 / 4) ≤ (X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁ := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hl _)]
      calc 2 * root X (1 / 4) * (Real.log X) ^ B₁
          ≤ 2 * root X (1 / 4) * (root X ((1 / 4 - δ) / 2) / 2) :=
            mul_le_mul_of_nonneg_left hm (by unfold root; positivity)
        _ = (X : ℝ) ^ (1 / 4 + (1 / 4 - δ) / 2) := by
            unfold root
            rw [show 2 * (X : ℝ) ^ (1 / 4 : ℝ) * ((X : ℝ) ^ ((1 / 4 - δ) / 2) / 2) =
              (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ ((1 / 4 - δ) / 2) by ring,
              ← Real.rpow_add hXp]
        _ ≤ (X : ℝ) ^ (1 / 2 - δ) :=
            Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁)
    have hge1 : 1 ≤ root X (1 / 4) := Real.one_le_rpow h1.le (by norm_num)
    change root X (1 / 4) ≤ (⌊(X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁⌋₊ : ℝ)
    linarith
  have hYr_lo : ∀ᶠ X : ℕ in atTop,
      root X η ≤ ((yDeltaGen X δ B₁ / (presieveCut X δ * presieveCut X δ) : ℕ) : ℝ) := by
    have hr_big := ((tendsto_rpow_atTop (show (0 : ℝ) < η / 2 by positivity)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
    filter_upwards [margin B₁ (η / 2) (by positivity), hr_big, hT_ge1, eventually_ge_atTop 2]
      with X hm hr4 hT2 hx
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
    have hl := Real.log_pos h1
    let T := presieveCut X δ
    let Y := yDeltaGen X δ B₁
    have hT_pos : 0 < T * T := by
      have hT1 : 1 ≤ T := Nat.le_floor (by dsimp at hT2; linarith)
      exact Nat.mul_pos hT1 hT1
    have hTT_le : ((T * T : ℕ) : ℝ) ≤ (X : ℝ) ^ δ := by
      push_cast
      calc (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) :=
            mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
              (by positivity) (by positivity)
        _ = (X : ℝ) ^ δ := by rw [← Real.rpow_add hXp]; congr 1; ring
    have hr_ge1 : 1 ≤ root X η := Real.one_le_rpow h1.le hη.le
    have hY_ge : 2 * ((root X η + 1) * ((T * T : ℕ) : ℝ)) ≤
        (X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁ := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hl _)]
      have h2r : 2 * (root X η + 1) ≤ 4 * root X η := by linarith
      calc 2 * ((root X η + 1) * ((T * T : ℕ) : ℝ)) * (Real.log X) ^ B₁
          = (2 * (root X η + 1)) * ((T * T : ℕ) : ℝ) * (Real.log X) ^ B₁ := by ring
        _ ≤ (4 * root X η) * (X : ℝ) ^ δ * (root X (η / 2) / 2) :=
            mul_le_mul (mul_le_mul h2r hTT_le (Nat.cast_nonneg _) (by unfold root; positivity))
              hm (by positivity) (by unfold root; positivity)
        _ = 2 * (root X η * (X : ℝ) ^ δ * root X (η / 2)) := by ring
        _ ≤ root X (η / 2) * (root X η * (X : ℝ) ^ δ * root X (η / 2)) :=
            mul_le_mul_of_nonneg_right (by dsimp [root] at hr4 ⊢; linarith) (by unfold root; positivity)
        _ = (X : ℝ) ^ (1 / 2 - δ) := by
            unfold root
            have heq : (X : ℝ) ^ (η / 2) * ((X : ℝ) ^ η * (X : ℝ) ^ δ * (X : ℝ) ^ (η / 2)) =
                (X : ℝ) ^ (η / 2 + η + δ + η / 2) := by
              rw [← Real.rpow_add hXp, ← Real.rpow_add hXp, ← Real.rpow_add hXp]; ring_nf
            rw [heq]; congr 1; unfold η; ring
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁)
    have hTT_ge1 : (1 : ℝ) ≤ ((T * T : ℕ) : ℝ) := by exact_mod_cast hT_pos
    have hY_mul : (⌊root X η⌋₊ + 1 : ℕ) * (T * T) ≤ Y := by
      have hcast : (((⌊root X η⌋₊ + 1) * (T * T) : ℕ) : ℝ) ≤ (Y : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hfl_r : (⌊root X η⌋₊ : ℝ) ≤ root X η := Nat.floor_le (by unfold root; positivity)
        have hprod1 : ((⌊root X η⌋₊ : ℝ) + 1) * ((T * T : ℕ) : ℝ) ≤
            (root X η + 1) * ((T * T : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hfl_r]) (by positivity)
        have hprod2 : 2 * ((root X η + 1) * ((T * T : ℕ) : ℝ)) ≤ (Y : ℝ) + 1 := by
          change _ ≤ (⌊(X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁⌋₊ : ℝ) + 1
          linarith only [hY_ge, hfl]
        have hge2 : (1 : ℝ) ≤ (root X η + 1) * ((T * T : ℕ) : ℝ) :=
          calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
            _ ≤ _ := mul_le_mul (by linarith only [hr_ge1]) hTT_ge1 zero_le_one (by linarith only [hr_ge1])
        linarith only [hprod1, hprod2, hge2]
      exact_mod_cast hcast
    have hdiv_nat : ⌊root X η⌋₊ + 1 ≤ Y / (T * T) := (Nat.le_div_iff_mul_le hT_pos).mpr hY_mul
    calc root X η ≤ (⌊root X η⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      _ ≤ ((Y / (T * T) : ℕ) : ℝ) := by exact_mod_cast hdiv_nat
  have hall := hS1.and (hplain.and (hbv.and (hT_ge1.and (hY_lo.and (hYr_lo.and
    ((absorb (A + 10)).and (absorb A)))))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hall
  filter_upwards [eventually_ge_atTop N₀] with X₀ hX₀_ge ρ hρ1 hρ_bd X hX_Icc he
  obtain ⟨hXX0, _⟩ := mem_Icc.mp hX_Icc
  obtain ⟨h1_main, hp_unif, hbv_X, hT2, hY4, hYr_eta, hxA10, hxA⟩ := hN₀ X (hX₀_ge.trans hXX0)
  obtain ⟨_, _, _, hT0_2, _, _, _, _⟩ := hN₀ X₀ hX₀_ge
  obtain ⟨h9, hl, _⟩ := hxA
  obtain ⟨_, _, hcostA10⟩ := hxA10
  have hlog_pos : 0 < Real.log X := by linarith
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hX1_r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  let T₀ := presieveCut X₀ δ
  let T := presieveCut X δ
  let Y := yDelta X δ A
  have hY_eq : Y = yDeltaGen X δ B₁ := rfl
  have hT0_1 : 1 ≤ T₀ := Nat.le_floor (by dsimp at hT0_2; linarith)
  have hT0_le_T : T₀ ≤ T := by
    unfold T₀ T presieveCut
    exact Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg X₀)
      (by exact_mod_cast hXX0) (by positivity))
  have hT1 : 1 ≤ T := hT0_1.trans hT0_le_T
  let Q₀ := Y * (T₀ * T₀)
  let Q := Y * (T * T)
  have hQ0_le_Q : Q₀ ≤ Q := Nat.mul_le_mul_left Y (Nat.mul_le_mul hT0_le_T hT0_le_T)
  have hTT_le : ((T * T : ℕ) : ℝ) ≤ (X : ℝ) ^ δ := by
    push_cast
    calc (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) :=
          mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
            (by positivity) (by positivity)
      _ = (X : ℝ) ^ δ := by rw [← Real.rpow_add hXp]; congr 1; ring
  have hY_le_roof : (Y : ℝ) ≤ Paper7Moving.roof X A := by
    rw [hY_eq]; unfold Paper7Moving.roof
    refine (Nat.floor_le (by positivity)).trans ?_
    have hnum : (X : ℝ) ^ (1 / 2 - δ) ≤ Real.sqrt X := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX1_r (by linarith)
    calc (X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁
        ≤ Real.sqrt X / (Real.log X) ^ B₁ := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ Real.sqrt X / (Real.log X) ^ (MovingScale.index A) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hlog_pos _)
            (Real.rpow_le_rpow_of_exponent_le hl (by unfold MovingScale.index B₁; linarith))
  have hQ_bv : (Q : ℝ) ≤ Real.sqrt X / (Real.log X) ^ (2 * A + 68 + 8) := by
    dsimp only [Q]; rw [hY_eq, Nat.cast_mul]
    calc (yDeltaGen X δ B₁ : ℝ) * ((T * T : ℕ) : ℝ)
        ≤ ((X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁) * (X : ℝ) ^ δ :=
          mul_le_mul (Nat.floor_le (by positivity)) hTT_le (Nat.cast_nonneg _) (by positivity)
      _ = Real.sqrt X / (Real.log X) ^ B₁ := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hXp, show 1 / 2 - δ + δ = 1 / 2 by ring,
            ← Real.sqrt_eq_rpow]
      _ ≤ Real.sqrt X / (Real.log X) ^ (2 * A + 68 + 8) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hlog_pos _)
            (Real.rpow_le_rpow_of_exponent_le hl (by unfold B₁; linarith))
  have hQ0_bv : (Q₀ : ℝ) ≤ Real.sqrt X / (Real.log X) ^ (2 * A + 68 + 8) :=
    (show (Q₀ : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ0_le_Q).trans hQ_bv
  have hQ0_nsqrt : Q₀ ≤ Nat.sqrt X := by
    rw [Nat.le_sqrt]
    have h1 : (Q₀ : ℝ) ≤ Real.sqrt X :=
      hQ0_bv.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by linarith)))
    have hsq := mul_le_mul h1 h1 (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hsq
    exact_mod_cast hsq
  have hQ0_X : Q₀ ≤ X := hQ0_nsqrt.trans (Nat.sqrt_le_self X)
  have hYX : Y ≤ X := (Nat.le_mul_of_pos_right Y (Nat.mul_pos hT0_1 hT0_1)).trans hQ0_X
  have hY1 : 1 ≤ Y := by
    have : (1 : ℝ) ≤ (Y : ℝ) := (Real.one_le_rpow hX1_r (by norm_num)).trans hY4
    exact_mod_cast this
  have hT0T0_X : T₀ * T₀ ≤ X := (Nat.le_mul_of_pos_left (T₀ * T₀) hY1).trans hQ0_X
  let ρ₂ := oddIndicator ρ
  have hρ2_1 : ρ₂ 1 = 1 := by
    dsimp [ρ₂, oddIndicator]
    rw [if_pos ⟨by decide, squarefree_one⟩, hρ1]
  have hρ2_sf : ∀ u, ¬ Squarefree u → ρ₂ u = 0 := by
    intro u hns; dsimp [ρ₂, oddIndicator]; rw [if_neg (fun h => hns h.2)]
  have hρ2_bd : ∀ u ∈ Icc 1 T₀, |ρ₂ u| ≤ 1 := by
    intro u hu; dsimp [ρ₂, oddIndicator]
    split_ifs
    · exact hρ_bd u hu
    · norm_num
  unfold oddSelbergPresieve
  change |S1Presieved X Y (boundedSqPresieve T₀ ρ₂) - (X : ℝ) * singular X| ≤ _
  rw [S1Presieved_fubini]
  have hr1_split : (∑ r ∈ Icc 1 (T₀ * T₀), selbergLambda T₀ ρ₂ r *
      ∑ d ∈ Icc 2 Y, weight d * prog X (Nat.lcm d r) 1) =
      S1 X Y + ∑ r ∈ Icc 2 (T₀ * T₀), selbergLambda T₀ ρ₂ r *
        ∑ d ∈ Icc 2 Y, weight d * prog X (Nat.lcm d r) 1 := by
    have hI : Icc 1 (T₀ * T₀) = insert 1 (Icc 2 (T₀ * T₀)) := by
      ext r; simp only [mem_Icc, mem_insert]
      have : 1 ≤ T₀ * T₀ := Nat.mul_pos hT0_1 hT0_1
      omega
    rw [hI, sum_insert (by simp), selbergLambda_one hT0_1 ρ₂ hρ2_1, one_mul]
    congr 1
    exact sum_congr rfl fun d _ => by rw [Nat.lcm_one_right]; rfl
  rw [hr1_split]
  have h_r1 : |S1 X Y - (X : ℝ) * singular X| ≤ K₁ * scale X A := by
    have hfl_Y : ⌊(Y : ℝ)⌋₊ = Y := Nat.floor_natCast Y
    simpa [Paper7Criterion.value, hfl_Y] using h1_main he (Y : ℝ) hY4 hY_le_roof
  have h_r2_split : (∑ r ∈ Icc 2 (T₀ * T₀), selbergLambda T₀ ρ₂ r *
      ∑ d ∈ Icc 2 Y, weight d * prog X (Nat.lcm d r) 1) =
      ((X : ℝ) * ∑ r ∈ Icc 2 (T₀ * T₀), selbergLambda T₀ ρ₂ r *
        ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)) +
      (∑ r ∈ Icc 2 (T₀ * T₀), selbergLambda T₀ ρ₂ r *
        ∑ d ∈ Icc 2 Y, weight d * (prog X (Nat.lcm d r) 1 - (X : ℝ) * localFactor X (Nat.lcm d r))) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h_r2_main : |(X : ℝ) * ∑ r ∈ Icc 2 (T₀ * T₀), selbergLambda T₀ ρ₂ r *
      ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)| ≤ 2304 * M * scale X A := by
    rw [abs_mul, abs_of_nonneg hXp.le]
    have hinner : |∑ r ∈ Icc 2 (T₀ * T₀), selbergLambda T₀ ρ₂ r *
        ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)| ≤
        2304 * M / (Real.log X) ^ A := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ r ∈ Icc 2 (T₀ * T₀),
          |selbergLambda T₀ ρ₂ r * ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)| ≤
            3 * (M / (Real.log X) ^ (A + 10)) * Real.log X *
              ((tau r) ^ 3 * (r.totient : ℝ)⁻¹) := by
        intro r hr
        obtain ⟨hr2, hrT0⟩ := mem_Icc.mp hr
        have hrhs_r_nn : 0 ≤ 3 * (M / (Real.log X) ^ (A + 10)) * Real.log X *
            ((tau r) ^ 3 * (r.totient : ℝ)⁻¹) :=
          mul_nonneg (by positivity)
            (mul_nonneg (pow_nonneg (tau_nonneg r) 3) (by positivity))
        by_cases hsf : Squarefree r
        · by_cases hcop : Nat.Coprime r X
          · have hr0 : 0 < r := by omega
            have hrX : r ≤ X := hrT0.trans hT0T0_X
            have hrTT : r ≤ T * T := hrT0.trans (Nat.mul_le_mul hT0_le_T hT0_le_T)
            have hYr_ge : Y / (T * T) ≤ Y / r := Nat.div_le_div_left hrTT hr0
            have hYr_root : root X η ≤ ((Y / r : ℕ) : ℝ) :=
              hYr_eta.trans (by exact_mod_cast hYr_ge)
            have hYr1 : 1 ≤ Y / r := by
              have : (1 : ℝ) ≤ ((Y / r : ℕ) : ℝ) :=
                (Real.one_le_rpow hX1_r hη.le).trans hYr_root
              exact_mod_cast this
            have hhz := higher_zero_annihilation (X := X) (Y := Y) (r := r)
              (ε := M / (Real.log X) ^ (A + 10)) hr2 hrX hYX hYr1 (fun t ht => by
                obtain ⟨ht1, ht2⟩ := mem_Icc.mp ht
                have hrX3 : r * X ≤ X ^ 3 := by
                  calc r * X ≤ X * X := Nat.mul_le_mul_right X hrX
                    _ ≤ X * X * X := Nat.le_mul_of_pos_right _ (by omega)
                    _ = X ^ 3 := by ring
                simpa only [show A + 7 + 3 = A + 10 by ring] using
                  hp_unif (r * X) t (Nat.mul_pos hr0 (by omega)) hrX3
                    (hYr_root.trans (by exact_mod_cast ht1)) (ht2.trans hYX))
            have hlam := selbergLambda_abs_le_tau_sq T₀ ρ₂ zero_le_one hρ2_bd hr0
            rw [one_pow, one_mul] at hlam
            have hloc_le : localFactor X r ≤ (r.totient : ℝ)⁻¹ := by
              unfold localFactor; rw [if_pos hcop]
            rw [abs_mul]
            calc |selbergLambda T₀ ρ₂ r| * |∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)|
                ≤ (tau r) ^ 2 * (3 * (M / (Real.log X) ^ (A + 10)) * Real.log X *
                    tau r * (r.totient : ℝ)⁻¹) :=
                  mul_le_mul hlam
                    (hhz.trans (mul_le_mul_of_nonneg_left hloc_le
                      (mul_nonneg (by positivity) (tau_nonneg r))))
                    (abs_nonneg _) (sq_nonneg _)
              _ = _ := by ring
          · -- Even without `hρ_cop`, `localFactor X (Nat.lcm d r) = 0` identically when `¬ Nat.Coprime r X`
            have hzero : (∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)) = 0 :=
              sum_eq_zero fun d _ => by
                rw [(noncoprime_progression_prime_sum_le (by omega) hl hcop).1, mul_zero]
            rw [hzero, mul_zero, abs_zero]; exact hrhs_r_nn
        · rw [selbergLambda_zero_of_not_squarefree T₀ ρ₂ hρ2_sf hsf, zero_mul, abs_zero]
          exact hrhs_r_nn
      refine (sum_le_sum hterm).trans ?_
      rw [← mul_sum]
      have hHX : VaughanDivisors.H X ≤ 2 * Real.log X := by unfold VaughanDivisors.H; linarith
      have hr_tot : (∑ r ∈ Icc 2 (T₀ * T₀), (tau r) ^ 3 * (r.totient : ℝ)⁻¹) ≤
          3 * (2 : ℝ) ^ 8 * (Real.log X) ^ 9 := by
        calc (∑ r ∈ Icc 2 (T₀ * T₀), (tau r) ^ 3 * (r.totient : ℝ)⁻¹)
            ≤ ∑ r ∈ Icc 1 X, 3 * Real.log X * ((tau r) ^ 3 * (r : ℝ)⁻¹) := by
              refine (sum_le_sum fun r hr => ?_).trans
                (sum_le_sum_of_subset_of_nonneg
                  (Icc_subset_Icc (by omega) hT0T0_X)
                  (fun r _ _ => mul_nonneg (by positivity)
                    (mul_nonneg (pow_nonneg (tau_nonneg r) 3) (by positivity))))
              obtain ⟨hr2, hrT0⟩ := mem_Icc.mp hr
              calc (tau r) ^ 3 * (r.totient : ℝ)⁻¹
                  ≤ (tau r) ^ 3 * (3 * Real.log X * (r : ℝ)⁻¹) :=
                    mul_le_mul_of_nonneg_left
                      (BVArithmetic.reciprocal hl (by omega) (hrT0.trans hT0T0_X))
                      (pow_nonneg (tau_nonneg r) 3)
                _ = _ := by ring
          _ = 3 * Real.log X * ∑ r ∈ Icc 1 X, (tau r) ^ 3 * (r : ℝ)⁻¹ := by rw [← mul_sum]
          _ ≤ 3 * Real.log X * (2 * Real.log X) ^ 8 :=
              mul_le_mul_of_nonneg_left
                ((tau_pow_inv_sum 3 X).trans (pow_le_pow_left₀ (hpos X) hHX 8)) (by positivity)
          _ = 3 * (2 : ℝ) ^ 8 * (Real.log X) ^ 9 := by ring
      have hLA := Real.rpow_pos_of_pos hlog_pos A
      have hLA10 := Real.rpow_pos_of_pos hlog_pos (A + 10)
      have hpow10 : (Real.log X) ^ (A + 10) = (Real.log X) ^ A * (Real.log X) ^ 10 := by
        rw [show A + 10 = A + ((10 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_add hlog_pos, Real.rpow_natCast]
      calc 3 * (M / (Real.log X) ^ (A + 10)) * Real.log X *
              (∑ r ∈ Icc 2 (T₀ * T₀), (tau r) ^ 3 * (r.totient : ℝ)⁻¹)
          ≤ 3 * (M / (Real.log X) ^ (A + 10)) * Real.log X *
              (3 * (2 : ℝ) ^ 8 * (Real.log X) ^ 9) :=
            mul_le_mul_of_nonneg_left hr_tot (by positivity)
        _ = 2304 * M / (Real.log X) ^ A := by
            rw [hpow10]; field_simp [hLA.ne', hlog_pos.ne']; ring
    calc (X : ℝ) * |∑ r ∈ Icc 2 (T₀ * T₀), _|
        ≤ (X : ℝ) * (2304 * M / (Real.log X) ^ A) := mul_le_mul_of_nonneg_left hinner hXp.le
      _ = 2304 * M * scale X A := by unfold scale; ring
  have h_r2_err : |∑ r ∈ Icc 2 (T₀ * T₀), selbergLambda T₀ ρ₂ r *
      ∑ d ∈ Icc 2 Y, weight d *
        (prog X (Nat.lcm d r) 1 - (X : ℝ) * localFactor X (Nat.lcm d r))| ≤
      (C_cs + 3 * (2 : ℝ) ^ 8) * scale X A := by
    let g (q : ℕ) : ℝ := Real.log X * (minProgErr X q + (Real.log X) ^ 2 + 2)
    have hg_nn : ∀ q ∈ Icc 1 Q₀, 0 ≤ g q := fun q _ =>
      mul_nonneg hlog_pos.le (add_nonneg (add_nonneg (minProgErr_nonneg hl q) (sq_nonneg _)) (by norm_num))
    have hstep1 : |∑ r ∈ Icc 2 (T₀ * T₀), selbergLambda T₀ ρ₂ r *
        ∑ d ∈ Icc 2 Y, weight d *
          (prog X (Nat.lcm d r) 1 - (X : ℝ) * localFactor X (Nat.lcm d r))| ≤
        ∑ q ∈ Icc 1 Q₀, (tau q) ^ 3 * g q := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun r hr => ?_).trans (triple_lcm_sum_le g hg_nn)
      rw [abs_mul]
      have hlam_le : |selbergLambda T₀ ρ₂ r| ≤
          ∑ _p ∈ (Icc 1 T₀ ×ˢ Icc 1 T₀).filter (fun p => Nat.lcm p.1 p.2 = r), (1 : ℝ) := by
        unfold selbergLambda
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
        obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp).1
        rw [abs_mul]; exact mul_le_one₀ (hρ2_bd p.1 h1) (abs_nonneg _) (hρ2_bd p.2 h2)
      have hd_le : |∑ d ∈ Icc 2 Y, weight d *
          (prog X (Nat.lcm d r) 1 - (X : ℝ) * localFactor X (Nat.lcm d r))| ≤
          ∑ d ∈ Icc 2 Y, g (Nat.lcm d r) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
        obtain ⟨hd2, hdY⟩ := mem_Icc.mp hd
        obtain ⟨hr2, hrT0⟩ := mem_Icc.mp hr
        have hq1 : 1 ≤ Nat.lcm d r := Nat.lcm_pos (by omega) (by omega)
        have hqX : Nat.lcm d r ≤ X :=
          ((Nat.div_le_self _ _).trans (Nat.mul_le_mul hdY hrT0)).trans hQ0_X
        rw [abs_mul]
        calc |weight d| * |prog X (Nat.lcm d r) 1 - (X : ℝ) * localFactor X (Nat.lcm d r)|
            ≤ Real.log X * (minProgErr X (Nat.lcm d r) + (Real.log X) ^ 2 + 2) :=
              mul_le_mul (BadModulus.weight_bound (by omega : 1 ≤ d) (hdY.trans hYX))
                (prog_one_approx he hl hq1 hqX) (abs_nonneg _) hlog_pos.le
          _ = g (Nat.lcm d r) := rfl
      calc |selbergLambda T₀ ρ₂ r| * _
          ≤ (∑ _p ∈ (Icc 1 T₀ ×ˢ Icc 1 T₀).filter (fun p => Nat.lcm p.1 p.2 = r), (1 : ℝ)) *
              (∑ d ∈ Icc 2 Y, g (Nat.lcm d r)) :=
            mul_le_mul hlam_le hd_le (abs_nonneg _) (sum_nonneg fun _ _ => zero_le_one)
        _ = _ := by rw [sum_mul]; exact sum_congr rfl fun _ _ => one_mul _
    refine hstep1.trans ?_
    have hsplit_g : (∑ q ∈ Icc 1 Q₀, (tau q) ^ 3 * g q) ≤
        Real.log X * (∑ q ∈ Icc 1 Q₀, (tau q) ^ 3 * minProgErr X q) +
          3 * (Real.log X) ^ 3 * ∑ q ∈ Icc 1 Q₀, (tau q) ^ 3 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      dsimp [g]
      have h1sq : (1 : ℝ) ≤ (Real.log X) ^ 2 := one_le_pow₀ hl
      have htau_L : 0 ≤ (tau q) ^ 3 * Real.log X :=
        mul_nonneg (pow_nonneg (tau_nonneg q) 3) hlog_pos.le
      have hdiff : Real.log X * ((tau q) ^ 3 * minProgErr X q) +
            3 * (Real.log X) ^ 3 * (tau q) ^ 3 -
          (tau q) ^ 3 * (Real.log X * (minProgErr X q + (Real.log X) ^ 2 + 2)) =
          ((tau q) ^ 3 * Real.log X) * (2 * ((Real.log X) ^ 2 - 1)) := by ring
      nlinarith only [h1sq, htau_L, hdiff]
    refine hsplit_g.trans ?_
    have herr1 : Real.log X * (∑ q ∈ Icc 1 Q₀, (tau q) ^ 3 * minProgErr X q) ≤ C_cs * scale X A := by
      have hbv_Q0 : (∑ q ∈ Icc 1 Q₀, oddFamily X q) ≤ B_bv * scale X (2 * A + 68) :=
        hbv_X Q₀ hQ0_bv
      have hcs := tau_pow_minProgErr_cauchy (k := 3) hl hQ0_X
      have hsum_nn : 0 ≤ ∑ q ∈ Icc 1 Q₀, (tau q) ^ 3 * minProgErr X q :=
        sum_nonneg fun q _ => mul_nonneg (pow_nonneg (tau_nonneg q) 3) (minProgErr_nonneg hl q)
      have hsq_le : (Real.log X * ∑ q ∈ Icc 1 Q₀, (tau q) ^ 3 * minProgErr X q) ^ 2 ≤
          (C_cs * scale X A) ^ 2 := by
        have hLA := Real.rpow_pos_of_pos hlog_pos A
        have hpow : (Real.log X) ^ (2 * A + 68) =
            ((Real.log X) ^ A) ^ 2 * (Real.log X) ^ 68 := by
          rw [← Real.rpow_two, ← Real.rpow_mul hlog_pos.le, mul_comm A 2,
            show 2 * A + 68 = 2 * A + ((68 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_add hlog_pos, Real.rpow_natCast]
        calc (Real.log X * ∑ q ∈ Icc 1 Q₀, (tau q) ^ 3 * minProgErr X q) ^ 2
            = (Real.log X) ^ 2 * (∑ q ∈ Icc 1 Q₀, (tau q) ^ 3 * minProgErr X q) ^ 2 := by ring
          _ ≤ (Real.log X) ^ 2 * (5 * (2 : ℝ) ^ 64 * (X : ℝ) * (Real.log X) ^ 65 *
                (B_bv * scale X (2 * A + 68))) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have hcs64 : (∑ q ∈ Icc 1 Q₀, (tau q) ^ 3 * minProgErr X q) ^ 2 ≤
                  5 * (2 : ℝ) ^ 64 * (X : ℝ) * (Real.log X) ^ 65 * ∑ q ∈ Icc 1 Q₀, oddFamily X q := by
                have h := hcs
                rwa [show 2 ^ (2 * 3) = 64 by norm_num, show 64 + 1 = 65 by norm_num] at h
              exact hcs64.trans (mul_le_mul_of_nonneg_left hbv_Q0 (by positivity))
          _ ≤ (C_cs * scale X A) ^ 2 := by
              dsimp [C_cs]; rw [mul_pow, Real.sq_sqrt (by positivity)]
              unfold scale; rw [hpow, div_pow]
              have hLA2 : 0 < ((Real.log X) ^ A) ^ 2 := sq_pos_of_pos hLA
              have hL68 : 0 < (Real.log X) ^ 68 := pow_pos hlog_pos 68
              simp only [mul_div_assoc']
              rw [div_le_div_iff₀ (mul_pos hLA2 hL68) hLA2]
              have h67 : (Real.log X) ^ 67 ≤ (Real.log X) ^ 68 :=
                pow_le_pow_right₀ hl (by omega)
              have hpre : 0 ≤ 5 * (2 : ℝ) ^ 64 * B_bv * (X : ℝ) ^ 2 * ((Real.log X) ^ A) ^ 2 := by
                positivity
              have hlhs : (Real.log X) ^ 2 *
                  (5 * (2 : ℝ) ^ 64 * (X : ℝ) * (Real.log X) ^ 65 * (B_bv * (X : ℝ))) *
                  ((Real.log X) ^ A) ^ 2 =
                  (5 * (2 : ℝ) ^ 64 * B_bv * (X : ℝ) ^ 2 * ((Real.log X) ^ A) ^ 2) *
                    (Real.log X) ^ 67 := by ring
              have hrhs : 5 * (2 : ℝ) ^ 64 * B_bv * (X : ℝ) ^ 2 *
                  (((Real.log X) ^ A) ^ 2 * (Real.log X) ^ 68) =
                  (5 * (2 : ℝ) ^ 64 * B_bv * (X : ℝ) ^ 2 * ((Real.log X) ^ A) ^ 2) *
                    (Real.log X) ^ 68 := by ring
              rw [hlhs, hrhs]
              exact mul_le_mul_of_nonneg_left h67 hpre
      have hrhs_nn : 0 ≤ C_cs * scale X A := by dsimp [C_cs]; unfold scale; positivity
      rw [← Real.sqrt_sq (mul_nonneg hlog_pos.le hsum_nn), ← Real.sqrt_sq hrhs_nn]
      exact Real.sqrt_le_sqrt hsq_le
    have herr2 : 3 * (Real.log X) ^ 3 * (∑ q ∈ Icc 1 Q₀, (tau q) ^ 3) ≤
        3 * (2 : ℝ) ^ 8 * scale X A := by
      have hHQ : VaughanDivisors.H Q₀ ≤ 2 * Real.log X :=
        (hmono hQ0_X).trans (by unfold VaughanDivisors.H; linarith)
      calc 3 * (Real.log X) ^ 3 * (∑ q ∈ Icc 1 Q₀, (tau q) ^ 3)
          ≤ 3 * (Real.log X) ^ 3 * ((Q₀ : ℝ) * (VaughanDivisors.H Q₀) ^ 8) :=
            mul_le_mul_of_nonneg_left (tau_pow_sum 3 Q₀) (by positivity)
        _ ≤ 3 * (Real.log X) ^ 3 * ((Nat.sqrt X : ℝ) * (2 * Real.log X) ^ 8) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by exact_mod_cast hQ0_nsqrt) (pow_le_pow_left₀ (hpos Q₀) hHQ 8)
                (pow_nonneg (hpos Q₀) 8) (Nat.cast_nonneg _)) (by positivity)
        _ = 3 * (2 : ℝ) ^ 8 * (Nat.sqrt X : ℝ) * (Real.log X) ^ 11 := by ring
        _ ≤ 3 * (2 : ℝ) ^ 8 * (minorCost X * (Real.log X) ^ 10) := by
            unfold minorCost
            have hrhs : 3 * (2 : ℝ) ^ 8 * (16 * (Nat.sqrt X : ℝ) * (Real.log X) ^ 2 * (Real.log X) ^ 10) =
                48 * (2 : ℝ) ^ 8 * (Nat.sqrt X : ℝ) * (Real.log X) ^ 12 := by ring
            rw [hrhs]
            have h11_12 : (Real.log X) ^ 11 ≤ (Real.log X) ^ 12 :=
              pow_le_pow_right₀ hl (by omega)
            have hpre : 0 ≤ (2 : ℝ) ^ 8 * (Nat.sqrt X : ℝ) := by positivity
            have hL11_nn : 0 ≤ (Real.log X) ^ 11 := pow_nonneg hlog_pos.le 11
            nlinarith only [h11_12, hpre, hL11_nn]
        _ ≤ 3 * (2 : ℝ) ^ 8 * (scale X (A + 10) * (Real.log X) ^ 10) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcostA10 (by positivity)) (by positivity)
        _ = 3 * (2 : ℝ) ^ 8 * scale X A := by
            unfold scale
            have hLA := Real.rpow_pos_of_pos hlog_pos A
            rw [show A + 10 = A + ((10 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_add hlog_pos, Real.rpow_natCast]
            field_simp [hlog_pos.ne', hLA.ne']; ring
    exact (add_le_add herr1 herr2).trans_eq (by ring)
  rw [h_r2_split]
  have hs_nn : 0 ≤ scale X A := by unfold scale; positivity
  rw [abs_le] at h_r1 h_r2_main h_r2_err ⊢
  constructor <;> linarith

/-- Full-circle Parseval `L^2` log-saving on `z`-rough squarefree integers
    (`Paper 7`, Theorem 1.5(ii), line 219 & line 390):
    whenever `|{m ≤ X₀ : P^-(m) ≥ z}| ≤ C_η * X₀ / log X₀`, the full-circle `L^2` Parseval
    energy of `μ(m) log m` on `P^-(m) ≥ z` drops by one power of `log X₀` to `C_η * X₀ * log X₀`. -/
theorem z_rough_parseval_energy_saving {X₀ z : ℕ} {C_η : ℝ}
    (hx1 : 1 ≤ X₀) (hl : 0 < Real.log X₀)
    (hbuch : (((Icc 1 X₀).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p)).card : ℝ) ≤
      C_η * (X₀ : ℝ) / Real.log X₀) :
    let S_rough := (Icc 1 X₀).filter
      (fun m => Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p)
    (∫ α in (0 : ℝ)..1, ‖ShortProjection.F S_rough Paper7ShortTransfer.coeff α‖ ^ 2) ≤
      C_η * (X₀ : ℝ) * Real.log X₀ := by
  intro S_rough
  rw [ShortProjection.energy]
  have hpt : ∀ m ∈ S_rough, (Paper7ShortTransfer.coeff m) ^ 2 ≤ (Real.log X₀) ^ 2 := by
    intro m hm
    obtain ⟨hmI, _⟩ := mem_filter.mp hm
    obtain ⟨hm1, hmX⟩ := mem_Icc.mp hmI
    unfold Paper7ShortTransfer.coeff
    have hmu : |(moebius m : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    have hlog_le : Real.log (m : ℝ) ≤ Real.log X₀ :=
      Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmX)
    rw [← sq_abs, abs_mul, abs_of_nonneg hlog_nn]
    calc (|(moebius m : ℝ)| * Real.log (m : ℝ)) ^ 2
        ≤ (1 * Real.log X₀) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul hmu hlog_le hlog_nn zero_le_one) 2
      _ = (Real.log X₀) ^ 2 := by ring
  have hsub : S_rough ⊆ (Icc 1 X₀).filter (fun m => ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p) :=
    fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.2⟩
  have hcard : (S_rough.card : ℝ) ≤ C_η * (X₀ : ℝ) / Real.log X₀ :=
    (show (S_rough.card : ℝ) ≤ _ by exact_mod_cast card_le_card hsub).trans hbuch
  have _ := hx1
  calc (∑ m ∈ S_rough, (Paper7ShortTransfer.coeff m) ^ 2)
      ≤ ∑ _m ∈ S_rough, (Real.log X₀) ^ 2 := sum_le_sum hpt
    _ = (S_rough.card : ℝ) * (Real.log X₀) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (C_η * (X₀ : ℝ) / Real.log X₀) * (Real.log X₀) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = C_η * (X₀ : ℝ) * Real.log X₀ := by field_simp [hl.ne']; ring

/-- On `P^-(m) > T` where `W_P^+(m) = 1` (`presieve_rough_eq_one`), any `K_{U, V, Y}` bounded
    by `B_K * log X₀` on `T`-rough squarefree `m ≤ X₀` (automatic since `ω(m) ≤ 2 / δ`)
    satisfies `∑_{m ≤ X₀, P^-(m) > T, μ^2(m)=1} (W_P^+(m) K_{U, V, Y}(m))^2 ≤ B_K^2 C_δ X₀ log X₀`
    (`Paper 7`, Theorem 1.5(ii), line 219). -/
theorem z_rough_presieved_K_UVY_energy_saving {X₀ T U V Y : ℕ} {B_K C_δ : ℝ}
    (hT1 : 1 ≤ T) (hl : 0 < Real.log X₀) (hBK : 0 ≤ B_K)
    (ρ : ℕ → ℝ) (hρ1 : ρ 1 = 1)
    (hK_bd : ∀ m ∈ (Icc 1 X₀).filter
        (fun m => Squarefree m ∧ ∀ p : ℕ, p.Prime → p ≤ T → ¬ p ∣ m),
      |K_UVY U V Y m| ≤ B_K * Real.log X₀)
    (hbuch : (((Icc 1 X₀).filter
        (fun m => Squarefree m ∧ ∀ p : ℕ, p.Prime → p ≤ T → ¬ p ∣ m)).card : ℝ) ≤
      C_δ * (X₀ : ℝ) / Real.log X₀) :
    let S_T := (Icc 1 X₀).filter
      (fun m => Squarefree m ∧ ∀ p : ℕ, p.Prime → p ≤ T → ¬ p ∣ m)
    (∑ m ∈ S_T, (boundedSqPresieve T ρ m * K_UVY U V Y m) ^ 2) ≤
      B_K ^ 2 * C_δ * (X₀ : ℝ) * Real.log X₀ := by
  intro S_T
  have hpt : ∀ m ∈ S_T,
      (boundedSqPresieve T ρ m * K_UVY U V Y m) ^ 2 ≤ (B_K * Real.log X₀) ^ 2 := by
    intro m hm
    obtain ⟨hmI, _, hrough⟩ := mem_filter.mp hm
    have hm0 : 0 < m := (mem_Icc.mp hmI).1
    rw [presieve_rough_eq_one hT1 hm0 ρ hρ1 hrough, one_mul, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK_bd m hm) 2
  have _ := hBK
  calc (∑ m ∈ S_T, (boundedSqPresieve T ρ m * K_UVY U V Y m) ^ 2)
      ≤ ∑ _m ∈ S_T, (B_K * Real.log X₀) ^ 2 := sum_le_sum hpt
    _ = (S_T.card : ℝ) * (B_K * Real.log X₀) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (C_δ * (X₀ : ℝ) / Real.log X₀) * (B_K * Real.log X₀) ^ 2 :=
        mul_le_mul_of_nonneg_right hbuch (sq_nonneg _)
    _ = B_K ^ 2 * C_δ * (X₀ : ℝ) * Real.log X₀ := by field_simp [hl.ne']; ring

/-- GRH sub-linear short-interval Chebyshev deduction (`Paper 7`, Theorem 1.5(ii), line 219):
    from the GRH dyadic variance `∑_{2 ∣ X ≤ 2 X₀} |g(X)|^2 ≤ C_grh * X₀^(5/2 + δ/2 + ε)`,
    the number of even `X ∈ [X₀, X₀ + H]` (`H ≤ X₀`) with `|g(X)| ≥ η * X` is at most
    `(C_grh / η^2) * X₀^(1/2 + δ/2 + ε)` (`= o(H)` for `H ≥ X₀^(1/2 + δ/2 + 2ε)`). -/
theorem grh_presieved_short_interval_chebyshev {X₀ H : ℕ} {δ ε η C_grh : ℝ}
    (hx1 : 1 ≤ X₀) (hHX : H ≤ X₀) (hη : 0 < η)
    (g : ℕ → ℝ)
    (hvar : (∑ X ∈ (Icc 1 (2 * X₀)).filter Even, (g X) ^ 2) ≤
      C_grh * (X₀ : ℝ) ^ (5 / 2 + δ / 2 + ε)) :
    ((((Icc X₀ (X₀ + H)).filter Even).filter (fun X : ℕ => η * (X : ℝ) ≤ |g X|)).card : ℝ) ≤
      (C_grh / η ^ 2) * (X₀ : ℝ) ^ (1 / 2 + δ / 2 + ε) := by
  have hXp : (0 : ℝ) < X₀ := by exact_mod_cast hx1
  let τ : ℝ := η * (X₀ : ℝ)
  have hτ : 0 < τ := mul_pos hη hXp
  let I_ev := (Icc X₀ (X₀ + H)).filter Even
  have hsub_ev : I_ev ⊆ (Icc 1 (2 * X₀)).filter Even := fun X hX => by
    obtain ⟨hI, hev⟩ := mem_filter.mp hX
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hI
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hev⟩
  have hsub_bad : I_ev.filter (fun X : ℕ => η * (X : ℝ) ≤ |g X|) ⊆
      I_ev.filter (fun X : ℕ => τ ≤ |g X|) := fun X hX => by
    obtain ⟨hI, hge⟩ := mem_filter.mp hX
    have hX_ge : (X₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hI).1).1
    exact mem_filter.mpr ⟨hI, (mul_le_mul_of_nonneg_left hX_ge hη.le).trans hge⟩
  have hch := chebyshev_finset_card_bound I_ev g hτ
  have hsum_sub : (∑ X ∈ I_ev, (g X) ^ 2) ≤ C_grh * (X₀ : ℝ) ^ (5 / 2 + δ / 2 + ε) :=
    (sum_le_sum_of_subset_of_nonneg hsub_ev (fun _ _ _ => sq_nonneg _)).trans hvar
  have hexp_eq : (X₀ : ℝ) ^ (5 / 2 + δ / 2 + ε) =
      (X₀ : ℝ) ^ (1 / 2 + δ / 2 + ε) * (X₀ : ℝ) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hXp]; congr 1; ring
  calc (((I_ev.filter (fun X : ℕ => η * (X : ℝ) ≤ |g X|)).card : ℕ) : ℝ)
      ≤ ((I_ev.filter (fun X : ℕ => τ ≤ |g X|)).card : ℝ) := by exact_mod_cast card_le_card hsub_bad
    _ ≤ (∑ X ∈ I_ev, (g X) ^ 2) / τ ^ 2 := hch
    _ ≤ (C_grh * (X₀ : ℝ) ^ (5 / 2 + δ / 2 + ε)) / τ ^ 2 :=
        div_le_div_of_nonneg_right hsum_sub (sq_nonneg τ)
    _ = (C_grh / η ^ 2) * (X₀ : ℝ) ^ (1 / 2 + δ / 2 + ε) := by
        dsimp [τ]; rw [hexp_eq]; field_simp [hη.ne', hXp.ne']; ring

/- ### 3. Clause (iii): `(r, 1)`-Split Shifted Moebius Decoherence & `(2, 2)` Twin-Chowla Converse -/

def intMoebius (z : ℤ) : ℝ :=
  if 0 < z then (moebius z.natAbs : ℝ) else 0

def shiftedMobiusProd (shifts : List ℤ) (n : ℕ) : ℝ :=
  (shifts.map (fun h => intMoebius ((n : ℤ) + h))).prod

/-- Every `r`-fold shifted Moebius product `∏_{i = 1}^r μ(n + h_i)` is bounded by `1` in
    absolute value (`Paper 7`, Proof of Theorem 1.5(iii), line 392). -/
theorem shiftedMobiusProd_abs_le_one (shifts : List ℤ) (n : ℕ) :
    |shiftedMobiusProd shifts n| ≤ 1 := by
  unfold shiftedMobiusProd
  induction shifts with
  | nil => simp
  | cons h tl ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul]
    have hh : |intMoebius ((n : ℤ) + h)| ≤ 1 := by
      unfold intMoebius
      split_ifs
      · exact_mod_cast abs_moebius_le_one (n := ((n : ℤ) + h).natAbs)
      · norm_num
    exact mul_le_one₀ hh (abs_nonneg _) ih

/-- Exact shift approximation for `T_{X₁, X₂} = ∑_{1 ≤ n ≤ L} μ(X₁ - n) μ(X₂ - n)` when
    `X₀ ≤ X₁ ≤ X₂ ≤ L := X₀ + H`:
    `|T_{X₁, X₂} - ∑_{1 ≤ m ≤ X₀} μ(m) μ(m + (X₂ - X₁))| ≤ H`
    (`Paper 7`, Proof of Theorem 1.5(iii), line 396). -/
theorem reflected_mobius_corr_shift_approx {X₀ H X₁ X₂ : ℕ}
    (hH1 : 1 ≤ H) (h1_lo : X₀ ≤ X₁) (h12 : X₁ ≤ X₂) (h2_hi : X₂ ≤ X₀ + H) :
    |(∑ n ∈ Icc 1 (X₀ + H), (moebius (X₁ - n) : ℝ) * (moebius (X₂ - n) : ℝ)) -
      (∑ m ∈ Icc 1 X₀, (moebius m : ℝ) * (moebius (m + (X₂ - X₁)) : ℝ))| ≤ (H : ℝ) := by
  have hcut : (∑ n ∈ Icc 1 (X₀ + H), (moebius (X₁ - n) : ℝ) * (moebius (X₂ - n) : ℝ)) =
      ∑ n ∈ Icc 1 (X₁ - 1), (moebius (X₁ - n) : ℝ) * (moebius (X₂ - n) : ℝ) := by
    symm
    refine sum_subset (Icc_subset_Icc le_rfl (by omega)) fun n hn hnot => ?_
    rw [mem_Icc] at hn hnot
    have h0 : X₁ - n = 0 := by omega
    simp [h0]
  have hreidx : (∑ n ∈ Icc 1 (X₁ - 1), (moebius (X₁ - n) : ℝ) * (moebius (X₂ - n) : ℝ)) =
      ∑ m ∈ Icc 1 (X₁ - 1), (moebius m : ℝ) * (moebius (m + (X₂ - X₁)) : ℝ) := by
    refine sum_bij' (fun n _ => X₁ - n) (fun m _ => X₁ - m) ?_ ?_ ?_ ?_ ?_
    · intro n hn; dsimp only; obtain ⟨a, b⟩ := mem_Icc.mp hn; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m hm; dsimp only; obtain ⟨a, b⟩ := mem_Icc.mp hm; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro n hn; dsimp only; obtain ⟨a, b⟩ := mem_Icc.mp hn; omega
    · intro m hm; dsimp only; obtain ⟨a, b⟩ := mem_Icc.mp hm; omega
    · intro n hn; dsimp only
      obtain ⟨a, b⟩ := mem_Icc.mp hn
      have hsub : X₂ - n = (X₁ - n) + (X₂ - X₁) := by omega
      rw [hsub]
  rw [hcut, hreidx]
  by_cases hX1_gt : X₀ < X₁
  · have hsub_I : Icc 1 X₀ ⊆ Icc 1 (X₁ - 1) := Icc_subset_Icc le_rfl (by omega)
    rw [← sum_sdiff hsub_I, add_sub_cancel_right]
    have hsdiff : Icc 1 (X₁ - 1) \ Icc 1 X₀ = Icc (X₀ + 1) (X₁ - 1) := by
      ext m; simp only [mem_sdiff, mem_Icc]; omega
    rw [hsdiff]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (1 : ℝ) fun m _ => ?_).trans ?_
    · rw [abs_mul]
      have hm1 : |(moebius m : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have hm2 : |(moebius (m + (X₂ - X₁)) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      exact mul_le_one₀ hm1 (abs_nonneg _) hm2
    · rw [nsmul_eq_mul, mul_one, Nat.card_Icc]
      have hlen : (X₁ - 1) + 1 - (X₀ + 1) ≤ H := by omega
      exact_mod_cast hlen
  · have heq_X : X₀ = X₁ := by omega
    subst heq_X
    by_cases hX0_pos : 1 ≤ X₀
    · have hsub_I : Icc 1 (X₀ - 1) ⊆ Icc 1 X₀ := Icc_subset_Icc le_rfl (Nat.sub_le X₀ 1)
      rw [← sum_sdiff hsub_I,
        show ∀ a b : ℝ, b - (a + b) = -a from fun _ _ => by ring, abs_neg]
      have hsdiff : Icc 1 X₀ \ Icc 1 (X₀ - 1) = {X₀} := by
        ext m; simp only [mem_sdiff, mem_Icc, mem_singleton]; omega
      rw [hsdiff, sum_singleton, abs_mul]
      have hm1 : |(moebius X₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have hm2 : |(moebius (X₀ + (X₂ - X₀)) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have h1 : |(moebius X₀ : ℝ)| * |(moebius (X₀ + (X₂ - X₀)) : ℝ)| ≤ 1 :=
        mul_le_one₀ hm1 (abs_nonneg _) hm2
      have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
      exact h1.trans hH_ge1
    · have h0 : X₀ = 0 := by omega
      subst h0; simp

/-- Arbitrary-power `(r, 1)`-split shifted Moebius short-interval decoherence
    (`Paper 7`, Theorem 1.5(iii), `eq:r1-short-interval-decoherence`, line 222):
    building on `IntervalGram.short_interval`, averaged `2`-point shifted Moebius cancellation
    `∑_{1 ≤ h ≤ H} |∑_{m ≤ X₀} μ(m) μ(m + h)| ≤ δ_MRT * H * X₀` (Matomaki-Radziwill-Tao)
    forces short-interval `L^2` decoherence `= o(X₀^2)` for EVERY `r = shifts.length` and all
    shifts `shifts : List ℤ` simultaneously. -/
theorem r1_shifted_mobius_short_interval_decoherence
    (shifts : List ℤ) {X₀ H : ℕ} {δ_MRT : ℝ}
    (hx1 : 1 ≤ X₀) (hH1 : 1 ≤ H) (hHX : H ≤ X₀) (hδ : 0 ≤ δ_MRT)
    (hmrt : (∑ h ∈ Icc 1 H, |∑ m ∈ Icc 1 X₀, (moebius m : ℝ) * (moebius (m + h) : ℝ)|) ≤
      δ_MRT * (H : ℝ) * (X₀ : ℝ)) :
    let I_H := (Ioc X₀ (X₀ + H)).filter Even
    I_H.Nonempty →
    ((1 / (I_H.card : ℝ)) *
      ∑ X ∈ I_H, (∑ n ∈ Icc 1 (X - 1), shiftedMobiusProd shifts n * (moebius (X - n) : ℝ)) ^ 2) ^ 2 ≤
      8 * (((X₀ : ℝ) + (H : ℝ)) / ((X₀ : ℝ) * (I_H.card : ℝ)) +
           2 * δ_MRT * ((H : ℝ) / (I_H.card : ℝ)) +
           2 * ((H : ℝ) / (X₀ : ℝ)) * ((H : ℝ) / (I_H.card : ℝ))) * (X₀ : ℝ) ^ 4 := by
  intro I_H hne
  have hcard_pos : (0 : ℝ) < (I_H.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hXp : (0 : ℝ) < X₀ := by exact_mod_cast hx1
  let L := X₀ + H
  have hIL : ∀ X ∈ I_H, X ≤ L := fun X hX => (mem_Ioc.mp (mem_filter.mp hX).1).2
  have hgram := IntervalGram.short_interval I_H L hIL (shiftedMobiusProd shifts)
    (fun n _ => shiftedMobiusProd_abs_le_one shifts n)
  let T_corr (X Y : ℕ) : ℝ :=
    |∑ n ∈ Icc 1 L, (moebius (X - n) : ℝ) * (moebius (Y - n) : ℝ)|
  have hrow_bd : ∀ X₁ ∈ I_H,
      (∑ X₂ ∈ I_H, T_corr X₁ X₂) ≤
        ((X₀ : ℝ) + (H : ℝ)) + 2 * δ_MRT * (H : ℝ) * (X₀ : ℝ) + 2 * (H : ℝ) ^ 2 := by
    intro X₁ hX₁
    obtain ⟨hI₁, _⟩ := mem_filter.mp hX₁
    obtain ⟨hX₁_lo, hX₁_hi⟩ := mem_Ioc.mp hI₁
    -- Split `X₂ ∈ I_H` into `X₂ = X₁`, `X₁ < X₂`, and `X₂ < X₁`
    have hpt_T : ∀ X₂ ∈ I_H,
        T_corr X₁ X₂ ≤
          (if X₂ = X₁ then (L : ℝ) else 0) +
          (if X₁ < X₂ then
            |∑ m ∈ Icc 1 X₀, (moebius m : ℝ) * (moebius (m + (X₂ - X₁)) : ℝ)| + (H : ℝ)
           else 0) +
          (if X₂ < X₁ then
            |∑ m ∈ Icc 1 X₀, (moebius m : ℝ) * (moebius (m + (X₁ - X₂)) : ℝ)| + (H : ℝ)
           else 0) := by
      intro X₂ hX₂
      obtain ⟨hI₂, _⟩ := mem_filter.mp hX₂
      obtain ⟨hX₂_lo, hX₂_hi⟩ := mem_Ioc.mp hI₂
      rcases lt_trichotomy X₁ X₂ with hlt | rfl | hgt
      · rw [if_neg hlt.ne', if_pos hlt, if_neg (not_lt.mpr hlt.le), zero_add, add_zero]
        have hap := reflected_mobius_corr_shift_approx (X₀ := X₀) (H := H) hH1
          (by omega) hlt.le hX₂_hi
        have htri := (abs_sub_abs_le_abs_sub
          (∑ n ∈ Icc 1 L, (moebius (X₁ - n) : ℝ) * (moebius (X₂ - n) : ℝ))
          (∑ m ∈ Icc 1 X₀, (moebius m : ℝ) * (moebius (m + (X₂ - X₁)) : ℝ))).trans hap
        dsimp [T_corr]; linarith
      · rw [if_pos rfl, if_neg (lt_irrefl X₁), add_zero, add_zero]
        dsimp [T_corr]
        simpa [Nat.card_Icc] using IntervalGram.unit_dot (Icc 1 L)
          (fun n => (moebius (X₁ - n) : ℝ)) (fun n => (moebius (X₁ - n) : ℝ))
          (fun n _ => by dsimp only; exact_mod_cast abs_moebius_le_one (n := X₁ - n))
          (fun n _ => by dsimp only; exact_mod_cast abs_moebius_le_one (n := X₁ - n))
      · rw [if_neg hgt.ne, if_neg (not_lt.mpr hgt.le), if_pos hgt, zero_add, zero_add]
        have hsym : T_corr X₁ X₂ = T_corr X₂ X₁ := by
          dsimp [T_corr]; congr 1; exact sum_congr rfl fun _ _ => mul_comm _ _
        rw [hsym]
        have hap := reflected_mobius_corr_shift_approx (X₀ := X₀) (H := H) hH1
          (by omega) hgt.le hX₁_hi
        have htri := (abs_sub_abs_le_abs_sub
          (∑ n ∈ Icc 1 L, (moebius (X₂ - n) : ℝ) * (moebius (X₁ - n) : ℝ))
          (∑ m ∈ Icc 1 X₀, (moebius m : ℝ) * (moebius (m + (X₁ - X₂)) : ℝ))).trans hap
        dsimp [T_corr]; linarith
    refine (sum_le_sum hpt_T).trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    have hdiag : (∑ X₂ ∈ I_H, if X₂ = X₁ then (L : ℝ) else 0) = (X₀ : ℝ) + (H : ℝ) := by
      rw [sum_ite_eq', if_pos hX₁]; dsimp [L]; push_cast; ring
    let g_shift (h : ℕ) : ℝ :=
      |∑ m ∈ Icc 1 X₀, (moebius m : ℝ) * (moebius (m + h) : ℝ)| + (H : ℝ)
    have hg_nn : ∀ h, 0 ≤ g_shift h := fun h => by dsimp [g_shift]; positivity
    have hupper : (∑ X₂ ∈ I_H, if X₁ < X₂ then g_shift (X₂ - X₁) else 0) ≤
        δ_MRT * (H : ℝ) * (X₀ : ℝ) + (H : ℝ) ^ 2 := by
      rw [← sum_filter]
      let S_up := I_H.filter (fun X₂ => X₁ < X₂)
      have hinj_up : Set.InjOn (fun X₂ => X₂ - X₁) S_up := by
        intro a ha b hb heq; dsimp at heq
        have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega
      have hsub_up : S_up.image (fun X₂ => X₂ - X₁) ⊆ Icc 1 H := by
        intro h hh; obtain ⟨X₂, hX₂_s, rfl⟩ := mem_image.mp hh
        obtain ⟨hI2, hlt⟩ := mem_filter.mp hX₂_s
        obtain ⟨hlo2, hhi2⟩ := mem_Ioc.mp (mem_filter.mp hI2).1
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      calc (∑ X₂ ∈ S_up, g_shift (X₂ - X₁))
          = ∑ h ∈ S_up.image (fun X₂ => X₂ - X₁), g_shift h :=
            (sum_image hinj_up).symm
        _ ≤ ∑ h ∈ Icc 1 H, g_shift h :=
            sum_le_sum_of_subset_of_nonneg hsub_up (fun h _ _ => hg_nn h)
        _ = (∑ h ∈ Icc 1 H, |∑ m ∈ Icc 1 X₀, (moebius m : ℝ) * (moebius (m + h) : ℝ)|) +
              (H : ℝ) ^ 2 := by
            dsimp [g_shift]; rw [sum_add_distrib, sum_const, Nat.card_Icc,
              show H + 1 - 1 = H by omega, nsmul_eq_mul]; ring
        _ ≤ δ_MRT * (H : ℝ) * (X₀ : ℝ) + (H : ℝ) ^ 2 := add_le_add_right hmrt _
    have hlower : (∑ X₂ ∈ I_H, if X₂ < X₁ then g_shift (X₁ - X₂) else 0) ≤
        δ_MRT * (H : ℝ) * (X₀ : ℝ) + (H : ℝ) ^ 2 := by
      rw [← sum_filter]
      let S_lo := I_H.filter (fun X₂ => X₂ < X₁)
      have hinj_lo : Set.InjOn (fun X₂ => X₁ - X₂) S_lo := by
        intro a ha b hb heq; dsimp at heq
        have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega
      have hsub_lo : S_lo.image (fun X₂ => X₁ - X₂) ⊆ Icc 1 H := by
        intro h hh; obtain ⟨X₂, hX₂_s, rfl⟩ := mem_image.mp hh
        obtain ⟨hI2, hlt⟩ := mem_filter.mp hX₂_s
        obtain ⟨hlo2, hhi2⟩ := mem_Ioc.mp (mem_filter.mp hI2).1
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      calc (∑ X₂ ∈ S_lo, g_shift (X₁ - X₂))
          = ∑ h ∈ S_lo.image (fun X₂ => X₁ - X₂), g_shift h :=
            (sum_image hinj_lo).symm
        _ ≤ ∑ h ∈ Icc 1 H, g_shift h :=
            sum_le_sum_of_subset_of_nonneg hsub_lo (fun h _ _ => hg_nn h)
        _ = (∑ h ∈ Icc 1 H, |∑ m ∈ Icc 1 X₀, (moebius m : ℝ) * (moebius (m + h) : ℝ)|) +
              (H : ℝ) ^ 2 := by
            dsimp [g_shift]; rw [sum_add_distrib, sum_const, Nat.card_Icc,
              show H + 1 - 1 = H by omega, nsmul_eq_mul]; ring
        _ ≤ δ_MRT * (H : ℝ) * (X₀ : ℝ) + (H : ℝ) ^ 2 := add_le_add_right hmrt _
    rw [hdiag]; dsimp [g_shift] at hupper hlower; linarith
  have hdouble : (∑ X₁ ∈ I_H, ∑ X₂ ∈ I_H, T_corr X₁ X₂) ≤
      (I_H.card : ℝ) * (((X₀ : ℝ) + (H : ℝ)) + 2 * δ_MRT * (H : ℝ) * (X₀ : ℝ) + 2 * (H : ℝ) ^ 2) := by
    refine (sum_le_card_nsmul _ _ _ hrow_bd).trans ?_
    rw [nsmul_eq_mul]
  have hL3 : (L : ℝ) ^ 3 ≤ 8 * (X₀ : ℝ) ^ 3 := by
    have hL2 : (L : ℝ) ≤ 2 * (X₀ : ℝ) := by
      dsimp [L]; push_cast; linarith [show (H : ℝ) ≤ X₀ by exact_mod_cast hHX]
    calc (L : ℝ) ^ 3 ≤ (2 * (X₀ : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg L) hL2 3
      _ = 8 * (X₀ : ℝ) ^ 3 := by ring
  have hgram2 : (∑ X ∈ I_H, (∑ n ∈ Icc 1 (X - 1),
      shiftedMobiusProd shifts n * (moebius (X - n) : ℝ)) ^ 2) ^ 2 ≤
      8 * (X₀ : ℝ) ^ 3 * ((I_H.card : ℝ) *
        (((X₀ : ℝ) + (H : ℝ)) + 2 * δ_MRT * (H : ℝ) * (X₀ : ℝ) + 2 * (H : ℝ) ^ 2)) := by
    refine hgram.trans ?_
    exact mul_le_mul hL3 hdouble
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have _ := hH1; have _ := hδ
  rw [mul_pow, one_div, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hcard_pos)]
  refine hgram2.trans (le_of_eq ?_)
  field_simp [hcard_pos.ne', hXp.ne']; ring

/-- Trivial upper bound `|dubner X| ≤ X` on the `(2, 2)`-split four-point Moebius correlation
    (`Paper 7`, Theorem 1.5(iii)). -/
theorem dubner_abs_le (X : ℕ) :
    |Paper7Laplace.dubner X| ≤ (X : ℝ) := by
  rw [Paper7Laplace.endpoint_free]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (1 : ℝ) fun n _ => ?_).trans ?_
  · rw [abs_mul]
    exact mul_le_one₀ (Paper7Laplace.twin_bound n) (abs_nonneg _)
      (Paper7Laplace.twin_bound (X - n))
  · rw [nsmul_eq_mul, mul_one, Nat.card_Ioo]
    exact_mod_cast Nat.sub_le X 1

/-- Unconditional ZFC exponential tail bound for the Laplace-weighted Dubner correlation
    above `C * X₀` (`Paper 7`, Proof of Theorem 1.5(iii), line 396):
    `∑'_{j : ℕ} exp(-(C * X₀ + 1 + j) / X₀) * |dubner (C * X₀ + 1 + j)| ≤ 8 * exp(-C / 2) * X₀^2`. -/
theorem dubner_laplace_tail_bound {X₀ C : ℕ} (hx1 : 1 ≤ X₀) :
    Summable (fun k : ℕ => Real.exp (-(k : ℝ) / (X₀ : ℝ)) * |Paper7Laplace.dubner k|) ∧
    (∑' j : ℕ, Real.exp (-(((C * X₀ + 1 + j : ℕ) : ℝ)) / (X₀ : ℝ)) *
        |Paper7Laplace.dubner (C * X₀ + 1 + j)|) ≤
      8 * Real.exp (-(C : ℝ) / 2) * (X₀ : ℝ) ^ 2 := by
  have hX1 : (1 : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hx1
  have hXp : (0 : ℝ) < (X₀ : ℝ) := by linarith
  let r : ℝ := Real.exp (-1 / (2 * (X₀ : ℝ)))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hpt : ∀ k : ℕ,
      Real.exp (-(k : ℝ) / (X₀ : ℝ)) * |Paper7Laplace.dubner k| ≤
        2 * (X₀ : ℝ) * r ^ k := by
    intro k
    have h1 : (k : ℝ) / (2 * (X₀ : ℝ)) ≤ Real.exp ((k : ℝ) / (2 * (X₀ : ℝ))) := by
      linarith [Real.add_one_le_exp ((k : ℝ) / (2 * (X₀ : ℝ)))]
    have h2 : (k : ℝ) * Real.exp (-(k : ℝ) / (2 * (X₀ : ℝ))) ≤ 2 * (X₀ : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h1
        (by positivity : (0 : ℝ) ≤ 2 * (X₀ : ℝ) * Real.exp (-(k : ℝ) / (2 * (X₀ : ℝ))))
      have hlhs : ((k : ℝ) / (2 * (X₀ : ℝ))) *
          (2 * (X₀ : ℝ) * Real.exp (-(k : ℝ) / (2 * (X₀ : ℝ)))) =
          (k : ℝ) * Real.exp (-(k : ℝ) / (2 * (X₀ : ℝ))) := by
        field_simp [hXp.ne']; ring
      have hrhs : Real.exp ((k : ℝ) / (2 * (X₀ : ℝ))) *
          (2 * (X₀ : ℝ) * Real.exp (-(k : ℝ) / (2 * (X₀ : ℝ)))) = 2 * (X₀ : ℝ) := by
        calc Real.exp ((k : ℝ) / (2 * (X₀ : ℝ))) *
                (2 * (X₀ : ℝ) * Real.exp (-(k : ℝ) / (2 * (X₀ : ℝ))))
            = 2 * (X₀ : ℝ) *
                (Real.exp ((k : ℝ) / (2 * (X₀ : ℝ))) * Real.exp (-(k : ℝ) / (2 * (X₀ : ℝ)))) := by
              ring
          _ = 2 * (X₀ : ℝ) := by
              rw [← Real.exp_add, show (k : ℝ) / (2 * (X₀ : ℝ)) + -(k : ℝ) / (2 * (X₀ : ℝ)) = 0 by ring,
                Real.exp_zero, mul_one]
      rwa [hlhs, hrhs] at hm
    have hrk : r ^ k = Real.exp (-(k : ℝ) / (2 * (X₀ : ℝ))) := by
      dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_sp : Real.exp (-(k : ℝ) / (X₀ : ℝ)) =
        Real.exp (-(k : ℝ) / (2 * (X₀ : ℝ))) * r ^ k := by
      rw [hrk, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-(k : ℝ) / (X₀ : ℝ)) * |Paper7Laplace.dubner k|
        ≤ Real.exp (-(k : ℝ) / (X₀ : ℝ)) * (k : ℝ) :=
          mul_le_mul_of_nonneg_left (dubner_abs_le k) (Real.exp_pos _).le
      _ = ((k : ℝ) * Real.exp (-(k : ℝ) / (2 * (X₀ : ℝ)))) * r ^ k := by
          rw [hexp_sp]; ring
      _ ≤ (2 * (X₀ : ℝ)) * r ^ k :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hr_pos.le k)
  have hgeom : Summable (fun k : ℕ => 2 * (X₀ : ℝ) * r ^ k) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left (2 * (X₀ : ℝ))
  have hsum : Summable (fun k : ℕ => Real.exp (-(k : ℝ) / (X₀ : ℝ)) * |Paper7Laplace.dubner k|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt hgeom
  refine ⟨hsum, ?_⟩
  have hshift_sum : Summable (fun j : ℕ =>
      Real.exp (-(((C * X₀ + 1 + j : ℕ) : ℝ)) / (X₀ : ℝ)) *
        |Paper7Laplace.dubner (C * X₀ + 1 + j)|) :=
    (summable_nat_add_iff (C * X₀ + 1)).mpr hsum |>.congr fun j => by
      rw [Nat.add_comm j (C * X₀ + 1)]
  have hshift_geom : Summable (fun j : ℕ => (2 * (X₀ : ℝ) * r ^ (C * X₀ + 1)) * r ^ j) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _
  have htsum_le : (∑' j : ℕ, Real.exp (-(((C * X₀ + 1 + j : ℕ) : ℝ)) / (X₀ : ℝ)) *
      |Paper7Laplace.dubner (C * X₀ + 1 + j)|) ≤
      (2 * (X₀ : ℝ) * r ^ (C * X₀ + 1)) * (1 - r)⁻¹ := by
    calc _ ≤ ∑' j : ℕ, (2 * (X₀ : ℝ) * r ^ (C * X₀ + 1)) * r ^ j := by
          refine tsum_le_tsum (fun j => ?_) hshift_sum hshift_geom
          refine (hpt (C * X₀ + 1 + j)).trans_eq ?_
          rw [pow_add]; ring
      _ = (2 * (X₀ : ℝ) * r ^ (C * X₀ + 1)) * (1 - r)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
  have hr_pow : r ^ (C * X₀ + 1) ≤ Real.exp (-(C : ℝ) / 2) := by
    calc r ^ (C * X₀ + 1) = r ^ (C * X₀) * r := pow_succ r (C * X₀)
      _ ≤ r ^ (C * X₀) * 1 := mul_le_mul_of_nonneg_left hr_lt1.le (pow_nonneg hr_pos.le _)
      _ = Real.exp (-(C : ℝ) / 2) := by
          rw [mul_one]; dsimp [r]; rw [← Real.exp_nat_mul]; congr 1
          push_cast; field_simp [hXp.ne']; ring
  have hinv_le : (1 - r)⁻¹ ≤ 4 * (X₀ : ℝ) := by
    let u : ℝ := 1 / (2 * (X₀ : ℝ))
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hu_le1 : u ≤ 1 := by
      dsimp [u]; rw [div_le_one (by positivity)]; linarith
    have hexp_u : 1 + u ≤ Real.exp u := by
      linarith [Real.add_one_le_exp u]
    have hr_le : r ≤ (1 + u)⁻¹ := by
      have heq_r : r = (Real.exp u)⁻¹ := by
        dsimp [r, u]; rw [← Real.exp_neg]; congr 1; ring
      rw [heq_r]
      exact inv_anti₀ (by positivity) hexp_u
    have h1mr : 1 / (4 * (X₀ : ℝ)) ≤ 1 - r := by
      have h1 : 1 - (1 + u)⁻¹ ≤ 1 - r := by linarith
      have h2 : u / 2 ≤ 1 - (1 + u)⁻¹ := by
        have hpos1u : 0 < 1 + u := by positivity
        rw [le_sub_iff_add_le, ← le_sub_iff_add_le',
          show 1 - u / 2 = (2 - u) / 2 by ring, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        nlinarith [sq_nonneg u]
      have hu2 : u / 2 = 1 / (4 * (X₀ : ℝ)) := by dsimp [u]; ring
      linarith
    exact (inv_anti₀ (by positivity) h1mr).trans_eq (by field_simp [hXp.ne'])
  refine htsum_le.trans ?_
  calc (2 * (X₀ : ℝ) * r ^ (C * X₀ + 1)) * (1 - r)⁻¹
      ≤ (2 * (X₀ : ℝ) * Real.exp (-(C : ℝ) / 2)) * (4 * (X₀ : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr_pow (by positivity)) hinv_le
          (inv_nonneg.mpr (by linarith)) (by positivity)
    _ = 8 * Real.exp (-(C : ℝ) / 2) * (X₀ : ℝ) ^ 2 := by ring

/-- Complete unconditional ZFC proof of the converse implication in Paper 7, Theorem 1.5(iii)
    (line 228 & line 396): dyadic-average cancellation
    `(1 / X₀^2) * ∑_{2 ∣ X ≤ C X₀} |C_{2, 2}^{Dub}(X)| → 0` for every fixed integer `C ≥ 1`
    implies the Laplace-smoothed two-point Twin-Chowla asymptotic
    `(1 / X₀) * |∑'_{a ≥ 0} e^{-a / X₀} μ(a) μ(a + 2)| → 0` as `X₀ → ∞`. -/
theorem dyadic_dubner_implies_laplace_twin_chowla
    (hdyadic : ∀ C : ℕ, 1 ≤ C →
      Tendsto (fun X₀ : ℕ =>
        ((X₀ : ℝ)⁻¹) ^ 2 *
          ∑ k ∈ (Icc 2 (C * X₀)).filter Even, |Paper7Laplace.dubner k|)
        atTop (𝓝 0)) :
    Tendsto (fun X₀ : ℕ =>
      (X₀ : ℝ)⁻¹ * |∑' n : ℕ, Real.exp (-(n : ℝ) / (X₀ : ℝ)) * Paper7Laplace.twin n|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_tendsto : Tendsto (fun C : ℕ => 8 * Real.exp (-(C : ℝ) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun C : ℕ => (C : ℝ) / 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h2 : Tendsto (fun C : ℕ => Real.exp (-(C : ℝ) / 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    simpa only [mul_zero] using h2.const_mul (8 : ℝ)
  have hε2_pos : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨C₀, hC₀⟩ := (Metric.tendsto_atTop.mp htail_tendsto) (ε ^ 2 / 2) hε2_pos
  let C : ℕ := max 1 C₀
  have hC1 : 1 ≤ C := le_max_left 1 C₀
  have htail_small : 8 * Real.exp (-(C : ℝ) / 2) < ε ^ 2 / 2 := by
    have hd := hC₀ C (le_max_right 1 C₀)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd
    exact hd
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (hdyadic C hC1)) (ε ^ 2 / 2) hε2_pos
  refine ⟨max 1 N₀, fun X₀ hX₀_ge => ?_⟩
  have hx1 : 1 ≤ X₀ := (le_max_left 1 N₀).trans hX₀_ge
  have hXp : (0 : ℝ) < X₀ := by exact_mod_cast hx1
  have hdyad_small : ((X₀ : ℝ)⁻¹) ^ 2 *
      (∑ k ∈ (Icc 2 (C * X₀)).filter Even, |Paper7Laplace.dubner k|) < ε ^ 2 / 2 := by
    have hd := hN₀ X₀ ((le_max_right 1 N₀).trans hX₀_ge)
    have hnn : 0 ≤ ((X₀ : ℝ)⁻¹) ^ 2 *
        ∑ k ∈ (Icc 2 (C * X₀)).filter Even, |Paper7Laplace.dubner k| := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    exact hd
  let g (k : ℕ) : ℝ :=
    if 2 ∣ k ∧ 2 ≤ k then Real.exp (-(k : ℝ) / (X₀ : ℝ)) * Paper7Laplace.dubner k else 0
  let g_abs (k : ℕ) : ℝ := Real.exp (-(k : ℝ) / (X₀ : ℝ)) * |Paper7Laplace.dubner k|
  obtain ⟨hsum_abs, htail_bd⟩ := dubner_laplace_tail_bound (C := C) hx1
  have hg_le : ∀ k : ℕ, ‖g k‖ ≤ g_abs k := by
    intro k; rw [Real.norm_eq_abs]; dsimp only [g, g_abs]
    split_ifs
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    · rw [abs_zero]; positivity
  have hsum_g_norm : Summable (fun k : ℕ => ‖g k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg_le hsum_abs
  have hlap := Paper7Laplace.laplace_square hXp
  have hsq_le : (∑' n : ℕ, Real.exp (-(n : ℝ) / (X₀ : ℝ)) * Paper7Laplace.twin n) ^ 2 ≤
      (∑ k ∈ (Icc 2 (C * X₀)).filter Even, |Paper7Laplace.dubner k|) +
        8 * Real.exp (-(C : ℝ) / 2) * (X₀ : ℝ) ^ 2 := by
    rw [← hlap]
    change ∑' k : ℕ, g k ≤ _
    have h1 : ∑' k : ℕ, g k ≤ ∑' k : ℕ, ‖g k‖ :=
      le_abs_self _ |>.trans (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_g_norm)
    refine h1.trans ?_
    rw [← sum_add_tsum_nat_add (f := fun k : ℕ => ‖g k‖) (C * X₀ + 1) hsum_g_norm]
    have hhead : (∑ k ∈ range (C * X₀ + 1), ‖g k‖) ≤
        ∑ k ∈ (Icc 2 (C * X₀)).filter Even, |Paper7Laplace.dubner k| := by
      have heq_f : (∑ k ∈ range (C * X₀ + 1), ‖g k‖) =
          ∑ k ∈ (Icc 2 (C * X₀)).filter Even,
            Real.exp (-(k : ℝ) / (X₀ : ℝ)) * |Paper7Laplace.dubner k| := by
        have hset : (range (C * X₀ + 1)).filter (fun k => 2 ∣ k ∧ 2 ≤ k) =
            (Icc 2 (C * X₀)).filter Even := by
          ext k; simp only [mem_filter, mem_range, mem_Icc, even_iff_two_dvd]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h3, by omega⟩, h2⟩,
                 fun ⟨⟨h3, h1⟩, h2⟩ => ⟨by omega, h2, h3⟩⟩
        rw [← hset, sum_filter]
        refine sum_congr rfl fun k _ => ?_
        rw [Real.norm_eq_abs]; dsimp only [g]
        split_ifs
        · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        · exact abs_zero
      rw [heq_f]
      refine sum_le_sum fun k _ => ?_
      have hexp1 : Real.exp (-(k : ℝ) / (X₀ : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) hXp.le)
      exact mul_le_of_le_one_left (abs_nonneg _) hexp1
    have htail2 : (∑' j : ℕ, ‖g (j + (C * X₀ + 1))‖) ≤
        8 * Real.exp (-(C : ℝ) / 2) * (X₀ : ℝ) ^ 2 := by
      have hs1 : Summable (fun j : ℕ => ‖g (j + (C * X₀ + 1))‖) :=
        (summable_nat_add_iff (f := fun k : ℕ => ‖g k‖) (C * X₀ + 1)).mpr hsum_g_norm
      have hs2 : Summable (fun j : ℕ => g_abs (j + (C * X₀ + 1))) :=
        (summable_nat_add_iff (f := g_abs) (C * X₀ + 1)).mpr hsum_abs
      have hle1 : (∑' j : ℕ, ‖g (j + (C * X₀ + 1))‖) ≤ ∑' j : ℕ, g_abs (j + (C * X₀ + 1)) :=
        tsum_le_tsum (fun j => hg_le (j + (C * X₀ + 1))) hs1 hs2
      have heq2 : (∑' j : ℕ, g_abs (j + (C * X₀ + 1))) =
          ∑' j : ℕ, Real.exp (-(((C * X₀ + 1 + j : ℕ) : ℝ)) / (X₀ : ℝ)) *
            |Paper7Laplace.dubner (C * X₀ + 1 + j)| :=
        tsum_congr fun j => by dsimp only [g_abs]; rw [Nat.add_comm]
      exact (hle1.trans_eq heq2).trans htail_bd
    exact add_le_add hhead htail2
  let val : ℝ := (X₀ : ℝ)⁻¹ *
    |∑' n : ℕ, Real.exp (-(n : ℝ) / (X₀ : ℝ)) * Paper7Laplace.twin n|
  have hval_nn : 0 ≤ val := by dsimp [val]; positivity
  have hval_sq : val ^ 2 < ε ^ 2 := by
    have h1 : val ^ 2 ≤ ((X₀ : ℝ)⁻¹) ^ 2 *
        (∑ k ∈ (Icc 2 (C * X₀)).filter Even, |Paper7Laplace.dubner k|) +
          8 * Real.exp (-(C : ℝ) / 2) := by
      dsimp [val]
      rw [mul_pow, sq_abs]
      calc ((X₀ : ℝ)⁻¹) ^ 2 *
              (∑' n : ℕ, Real.exp (-(n : ℝ) / (X₀ : ℝ)) * Paper7Laplace.twin n) ^ 2
          ≤ ((X₀ : ℝ)⁻¹) ^ 2 *
              ((∑ k ∈ (Icc 2 (C * X₀)).filter Even, |Paper7Laplace.dubner k|) +
                8 * Real.exp (-(C : ℝ) / 2) * (X₀ : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
        _ = ((X₀ : ℝ)⁻¹) ^ 2 *
              (∑ k ∈ (Icc 2 (C * X₀)).filter Even, |Paper7Laplace.dubner k|) +
              8 * Real.exp (-(C : ℝ) / 2) := by
            field_simp [hXp.ne']
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn]
  nlinarith [hval_sq, hval_nn, hε]

end

#print axioms blockB_pairwise_disjoint
#print axioms compBlockB_card_le
#print axioms short_interval_block_partition_formula
#print axioms short_interval_S21_variance_from_fejer
#print axioms comp_static_identity
#print axioms chebyshev_finset_card_bound
#print axioms short_interval_simultaneous_almost_all
#print axioms pell_theta_star_enclosure
#print axioms oddSelbergLambda_even_eq_zero
#print axioms noncoprime_progression_prime_sum_le
#print axioms uniform_odd_presieved_S1_dyadic
#print axioms z_rough_parseval_energy_saving
#print axioms z_rough_presieved_K_UVY_energy_saving
#print axioms grh_presieved_short_interval_chebyshev
#print axioms shiftedMobiusProd_abs_le_one
#print axioms reflected_mobius_corr_shift_approx
#print axioms r1_shifted_mobius_short_interval_decoherence
#print axioms dubner_abs_le
#print axioms dubner_laplace_tail_bound
#print axioms dyadic_dubner_implies_laplace_twin_chowla
end GoldbachZfcReduction.Paper7ShortInterval
