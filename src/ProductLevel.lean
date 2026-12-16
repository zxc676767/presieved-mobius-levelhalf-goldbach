import ProductBV
import ProductLow
import Paper7Hyperbola

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductLevel
noncomputable section
open Filter Finset Real ProductLow Paper7Series
open RoughLength (length)
open UniformTransfer QuarterRange RoughLevels
open CollarPower (cut value)
open PowerWindow Paper7PrimeRows PowerLengths

theorem available {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, start X ≤ limit X A ∧ limit X A ≤ X ∧
      (limit X A:ℝ) ≤ √X/(log X)^(A+1+8) := by
  filter_upwards [window,RoughRange.exists_cut,SquareScales.margin (A+1+8) (1/40)
    (by norm_num)] with X hw hc hm
  have hg := (hw 0 le_rfl (by norm_num)).1
  have hl : 1 ≤ log X := by linarith [hg.big]
  have hp : 0 < log X := by linarith
  have hd : (limit X A:ℝ) ≤ √X/(log X)^(A+1+8) := Nat.floor_le (by positivity)
  have hu : (↑(limit X A):ℝ) ≤ X := (hd.trans (div_le_self (sqrt_nonneg _)
    (one_le_rpow hl (by linarith)))).trans ((Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg (α:=ℝ) X,
      le_self_pow₀ (show (1:ℝ) ≤ X by exact_mod_cast hg.pos) (by decide : (2:ℕ) ≠ 0)⟩) : √(X:ℝ) ≤ (X:ℝ))
  exact ⟨Nat.le_floor (RoughRange.sized (by linarith : 0 < A+1+8) hg hm hc
    ((le_max_left _ _).trans hg.top) le_rfl),by exact_mod_cast hu,hd⟩

theorem lengths {X Y : ℕ} (hb : PowerReciprocal.sumInv X Y ≤ 56) :
    |length X Y| ≤ X*56 := by
  have hp : 0 ≤ length X Y :=
    sum_nonneg fun p hh => sub_nonneg.mpr (by exact_mod_cast (bounds hh).2.2.1.le)
  rw [abs_of_nonneg hp]
  exact (sum_le_sum fun p _ => sub_le_self (stop X p:ℝ)
    (Nat.cast_nonneg (α:=ℝ) Y)).trans (RoughLength.total hb)

theorem initial_bound {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      let Y := cut X ε
      ∀ D : ℕ, start X ≤ D → D ≤ limit X A →
        |initial X Y D - length X Y * singular X| ≤ K * scale X A := by
  obtain ⟨B,hb,hB⟩ := ProductBV.progressions (b:=A+1) (by linarith)
  obtain ⟨C,hc,hC⟩ := RoughRange.means ha
  refine ⟨B+56*C,by positivity,?_⟩
  filter_upwards [hB,hC,available ha,PowerReciprocal.bounded,absorb A] with X hv hw ht hu hx
  intro he ε h0 h1 Y D hd hD
  have hp : 0 < log X := by linarith [hx.2.1]
  have hl := hD.trans ht.2.1
  have hf := (estimate hl Y).trans (mul_le_mul_of_nonneg_left
    (hv he ε h0 h1 D ((Nat.cast_le.mpr hD).trans ht.2.2)) hp.le)
  have hg : |RoughShort.baseline X D - singular X| ≤ C/(log X)^A := hw he D hd hl
  apply (abs_sub_le _ (length X Y * RoughShort.baseline X D) _).trans
  rw [← mul_sub,abs_mul,add_mul]
  refine add_le_add (hf.trans ?_) ((mul_le_mul (lengths (hu ε h0 h1)) hg (abs_nonneg _)
    (by positivity)).trans (le_of_eq (by unfold scale; ring)))
  rw [mul_left_comm,show log X * scale X (A+1) = scale X A by
    simpa only [rpow_one] using BVMean.scale_add hp A 1]

theorem stability {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      let Y := cut X ε
      ∀ D E : ℕ, start X ≤ D → D ≤ limit X A → start X ≤ E → E ≤ limit X A →
        |ProductLow.tail X Y D - ProductLow.tail X Y E| ≤ K * scale X A := by
  obtain ⟨B,hb,hB⟩ := initial_bound ha
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [hB] with X h
  intro he ε h0 h1 Y D E hd hd' he' he''
  have hv := abs_le.mp (h he ε h0 h1 D hd hd')
  have hw := abs_le.mp (h he ε h0 h1 E he' he'')
  rw [abs_le]
  constructor <;> linarith only [hv,hw,ProductLow.identity X Y D,ProductLow.identity X Y E]

theorem expansion {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      let Y := cut X ε
      ∀ D : ℕ, start X ≤ D → D ≤ limit X A →
        |value X ε - length X Y * singular X - ProductLow.tail X Y D| ≤ K * scale X A := by
  obtain ⟨B,hb,hB⟩ := Paper7Hyperbola.expansion ha
  obtain ⟨C,hc,hC⟩ := stability ha
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [hB,hC,RoughTotal.canonical ha] with X h h' hk
  intro he ε h0 h1 Y D hd hd'
  have hu : RoughTotal.admissible X Y A (fun _ => start X) :=
    fun p hp => ⟨le_rfl,(hk ε h0 h1 p hp).1⟩
  rw [add_mul]
  exact (abs_sub_le _ (ProductLow.tail X Y (start X)) _).trans
    (add_le_add (h he ε h0 h1 _ hu) (h' he ε h0 h1 _ _ le_rfl (hd.trans hd') hd hd'))

end

#print axioms available
#print axioms lengths
#print axioms initial_bound
#print axioms stability
#print axioms expansion
end GoldbachZfcReduction.ProductLevel
