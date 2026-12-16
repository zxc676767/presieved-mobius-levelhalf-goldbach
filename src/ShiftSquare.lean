import ShiftBridge
import ShiftDavenport
import ShiftStrip

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftSquare
noncomputable section
open Filter Finset Real UniformTransfer DualCounting ShiftBridge CollarPower QuarterRange

def valid (T : ℕ) (ε : ℕ → ℝ) := ∀ X ∈ block T, 0 ≤ ε X ∧ ε X ≤ 1/6
def normSq (T : ℕ) (f : ℕ → ℝ) := ∑ X ∈ block T, (f X)^2
def unitCost (T : ℕ) (A : ℝ) := T * (scale T A)^2
def target (ε : ℕ → ℝ) (X : ℕ) := DualMean.residual X (ε X)
def pure (ε : ℕ → ℝ) (D : ℕ → ℕ → ℕ) (X : ℕ) :=
    RoughPrimeSum.pure X (cut X (ε X)) (D X)
def level (T : ℕ) (A : ℝ) (ε : ℕ → ℝ) (D : ℕ → ℕ → ℕ) :=
    ∀ X ∈ block T, RoughTotal.admissible X (cut X (ε X)) A (D X)

theorem cost (T : ℕ) (A : ℝ) :
    unitCost T A = (T:ℝ)^3 / (log T)^(2*A) := by
  unfold unitCost scale
  rw [mul_comm (2:ℝ) A,show (log T)^(A*2) = ((log T)^A)^2 by
    simpa using rpow_mul_natCast (log_natCast_nonneg T) A 2]
  ring

theorem size (T : ℕ) : (block T).card ≤ T := by
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card (subset (half T) T)

theorem split (T : ℕ) (f g : ℕ → ℝ) :
    normSq T f ≤ 2*normSq T g + 2*normSq T (fun X => f X-g X) := by
  unfold normSq
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun X _ => by dsimp only; linarith only [sq_nonneg (f X-2*g X)]

theorem transfer {T : ℕ} {C A : ℝ} {f g : ℕ → ℝ}
    (h : ∀ X ∈ block T, |f X-g X| ≤ C*scale T A) :
    normSq T f ≤ 2*normSq T g + 2*C^2*unitCost T A := by
  apply (split T f g).trans
  apply add_le_add le_rfl
  have hh : normSq T (fun X => f X-g X) ≤ T*(C*scale T A)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size T)) (sq_nonneg _))
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun X hx => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h X hx) 2
  unfold unitCost
  linarith only [hh]

theorem bound {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ ε : ℕ → ℝ, valid T ε →
      ∀ K : ℝ, (∀ α ∈ Set.Icc (0:ℝ) 1, ‖ShiftWave.wave T (start T) α‖ ≤ K) →
      normSq T (target ε) ≤ 128*K^2*T*(log T)^4+C*unitCost T A := by
  obtain ⟨C,_,hC⟩ := pointwise ha
  refine ⟨2*C^2,by positivity,?_⟩
  filter_upwards [hC,absorb A] with T h ht
  intro ε he K hk
  let Y := fun X => cut X (ε X)
  have hv : normSq T (ShiftWave.moving T (start T) Y) ≤ 64*K^2*T*(log T)^4 :=
    (sum_le_sum_of_subset_of_nonneg (subset (half T) T) (fun _ _ _ => sq_nonneg _)).trans
      (ShiftWave.maximal (by linarith [ht.1]) ht.2.1 hk Y)
  have hh (X : ℕ) (hx : X ∈ block T) :
      |target ε X - ShiftWave.moving T (start T) Y X| ≤ C*scale T A :=
    h X hx _ (he X hx).1 (he X hx).2
  apply (transfer hh).trans
  linarith only [hv]

theorem maximal (hd : Paper7Joint.Davenport) {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ ε : ℕ → ℝ, valid T ε →
      normSq T (target ε) ≤ C * unitCost T A := by
  obtain ⟨C,hc,hC⟩ := bound ha
  obtain ⟨B,hb,hB⟩ := ShiftDavenport.spectrum hd (A:=A+2) (by linarith)
  refine ⟨128*B^2+C,by positivity,?_⟩
  filter_upwards [hC,hB,absorb A] with T h h' ht
  intro ε he
  have hl : 0 < log T := by linarith [ht.2.1]
  apply (h ε he _ (fun α _ => h' α)).trans
  rw [add_mul (128*B^2)]
  apply add_le_add _ le_rfl
  unfold unitCost scale
  rw [rpow_add hl,show (log T)^(2:ℝ) = (log T)^2 by norm_cast]
  exact le_of_eq (by field_simp; ring)

theorem remainder (hd : Paper7Joint.Davenport) {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℕ in atTop, ∀ ε : ℕ → ℝ, valid T ε →
      ∀ D : ℕ → ℕ → ℕ, level T A ε D → normSq T (pure ε D) ≤ K * unitCost T A := by
  obtain ⟨B,hb,hB⟩ := maximal hd ha
  obtain ⟨C,_,hC⟩ := original ha
  refine ⟨2*B+2*C^2,by positivity,?_⟩
  filter_upwards [hB,hC] with T h h'
  intro ε he D hD
  have hh (X : ℕ) (hx : X ∈ block T) :
      |pure ε D X - target ε X| ≤ C*scale T A := by
    rw [abs_sub_comm]
    exact h' X hx _ (he X hx).1 (he X hx).2 _ (hD X hx)
  apply (transfer hh).trans
  linarith only [h ε he]

end

#print axioms cost
#print axioms size
#print axioms split
#print axioms transfer
#print axioms bound
#print axioms maximal
#print axioms remainder
end GoldbachZfcReduction.ShiftSquare
