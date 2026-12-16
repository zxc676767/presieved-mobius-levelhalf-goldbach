import AnchorUniform

/- Paper 7, 1.1(i), 1.2(ii), 1.3(i). The only analytic parameters here
   are Decay and Progressions. The prime-pair implication also needs a signed bound. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Normalized
noncomputable section
open Filter UniformTransfer SquareScales OrdinaryRange Paper7Ordinary Paper7Series
open Paper7Cut WeightedPan DeletedPowers DeletedEndpoints CompositeExcess

theorem estimates (h : Decay) (hp : Progressions) {A : ℝ} (ha : 0 < A) :
    ∃ B C J : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ J ∧ ∀ᶠ X : ℕ in atTop, Even X →
      (∀ y : ℝ, root X (1/3) ≤ y → y ≤ cap X A →
        |SquareTransfer.branch X ⌊y⌋₊| ≤ (10+2*B+12*C)*scale X A) ∧
      (∀ y : ℝ, root X (1/4) ≤ y → y ≤ cap X A →
        |discrepancy X (dual X ⌊y⌋₊) ⌊y⌋₊| ≤ (2*B+2*C+9)*scale X A ∧
        |smallSum X ⌊y⌋₊ (gzero X) - X*singular X| ≤ (2*B+2+2*C+J)*scale X A ∧
        deltaHigh X ⌊y⌋₊ (dual X ⌊y⌋₊) ≤ 8*Real.log 2*(Nat.sqrt X:ℝ)*Real.log X ∧
        |comp X - (X*singular X + high X ⌊y⌋₊)| ≤ (2*B+2+2*C+J)*scale X A ∧
        |R X - (X*singular X + signedSum X ⌊y⌋₊)| ≤ (4*B+4*C+10+J)*scale X A ∧
        (∀ δ : ℝ, (4*B+4*C+11+J)*scale X A < δ*X*singular X →
          -(1-δ)*X*singular X ≤ signedSum X ⌊y⌋₊ →
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=X)) := by
  obtain ⟨B,C,hb,hc,hbc⟩ := joint h hp ha
  obtain ⟨J,hj,hJ⟩ := AnchorUniform.normalized h ha
  refine ⟨B,C,J,hb,hc,hj,?_⟩
  filter_upwards [hbc,hJ,QuarterRange.range ha] with X ht hn hq
  intro he
  obtain ⟨hs,hu⟩ := ht he
  refine ⟨hs,fun y h1 h2 => ?_⟩
  obtain ⟨hd,_,hv⟩ := hu y h1 h2
  obtain ⟨hl,hr⟩ := hv _ J (hn he)
  have hx := hq.1
  have hy := (hq.2.2.2.2.2 y h1 h2).1
  exact ⟨hd,hl,gzero_blind_high _ _ _ (by omega)
    ((show 1 ≤ QuarterRange.start X from Nat.succ_pos _).trans hy),hr⟩

theorem margin {δ A : ℝ} (hd : 0 < δ) (ha : 0 < A) (K : ℝ) :
    ∀ᶠ X : ℕ in atTop, K*scale X A < δ*X*singular X := by
  have ht := ((tendsto_rpow_atTop ha).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
    (eventually_gt_atTop (K/δ))
  filter_upwards [ht,eventually_ge_atTop 2] with X hx hu
  have h1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X from hu)
  have h0 : (0:ℝ) < X := by linarith
  have hl := Real.rpow_pos_of_pos (Real.log_pos h1) A
  change K/δ < (Real.log X)^A at hx
  rw [div_lt_iff₀ hd] at hx
  apply lt_of_lt_of_le _ (le_mul_of_one_le_right (by positivity) (positive X))
  rw [scale,← mul_div_assoc,div_lt_iff₀ hl]
  linarith only [mul_lt_mul_of_pos_right hx h0]

theorem one_sided (h : Decay) (hp : Progressions) {A δ : ℝ} (ha : 0 < A) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ y : ℝ, root X (1/4) ≤ y → y ≤ cap X A →
      -(1-δ)*X*singular X ≤ signedSum X ⌊y⌋₊ →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=X := by
  obtain ⟨B,C,J,_,_,_,hc⟩ := estimates h hp ha
  filter_upwards [hc,margin hd ha (4*B+4*C+11+J)] with X ht hm
  intro he y h1 h2
  exact ((ht he).2 y h1 h2).2.2.2.2.2 δ hm

theorem endpoint (h : Decay) (hp : Progressions) {A δ : ℝ} (ha : 0 < A) (hd : 0 < δ)
    (hs : ∀ᶠ X : ℕ in atTop, Even X →
      |signedSum X ⌊cap X A⌋₊| ≤ (1-δ)*singular X*X) :
    ∀ᶠ X : ℕ in atTop, Even X → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=X := by
  filter_upwards [hs,one_sided h hp ha hd,QuarterRange.range ha] with X hs' hv hq
  intro he
  obtain ⟨_,_,_,h1,h2,_⟩ := hq
  apply hv he _ (h1.trans h2) le_rfl
  exact le_trans (le_of_eq (by ring)) (abs_le.mp (hs' he)).1

end

#print axioms estimates
#print axioms margin
#print axioms one_sided
#print axioms endpoint
end GoldbachZfcReduction.Paper7Normalized
