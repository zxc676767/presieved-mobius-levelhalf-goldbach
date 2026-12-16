import ProductOrigin
import ProductPoint

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductProgression
noncomputable section
open Filter Finset Real ProductOrigin ProductLine ProductFlip Paper7Cut Asymptotics
open Paper7PrimeRows CollarPower RoughLevels Paper7Point WeightedPan
open scoped Classical

def term (X Y e p j : ℕ) :=
  weight (d X p e (first X Y e p)-2*p*j) * log (first X Y e p+2*e*j:ℕ)
def line (X Y D e p : ℕ) := ∑ j ∈ indices X Y D e p, term X Y e p j
def total (X Y D : ℕ) :=
  ∑ e ∈ Icc 1 (dual X D), ∑ p ∈ active X Y, line X Y D e p

variable {X Y e p D : ℕ}

theorem cardinality (hx : Even X) (he : 0 < e) (hp : p ∈ active X Y) (D : ℕ) :
    (support X Y e p D).card ≤ (X-1)/(2*p*e)+1 := by
  rw [← ProductOrigin.enumerate hx he hp D,
    card_image_of_injective _ (inject X Y p he)]
  apply (card_le_card (filter_subset _ _)).trans
  simp [Nat.card_Icc]

theorem sum (hx : Even X) (he : 0 < e) (hp : p ∈ active X Y) (D : ℕ) :
    line X Y D e p = ∑ m ∈ support X Y e p D, weight ((X-p*m)/e) * log m := by
  rw [← ProductOrigin.enumerate hx he hp D,sum_image (inject X Y p he).injOn]
  refine sum_congr rfl fun j hj => ?_
  have hr := ProductOrigin.reverse he (mem_filter.mp hj).2
  rw [term,← hr]
  rfl

theorem short (he : 0 < e) (hp : p ∈ active X Y) (h : X ≤ 2*p*e) (D : ℕ) :
    line X Y D e p =
      if first X Y e p ∈ support X Y e p D
      then weight (d X p e (first X Y e p)) * log (first X Y e p) else 0 := by
  have hu : 0 < 2*p*e := by have := (mem_filter.mp hp).2.1.pos; positivity
  have hh := Nat.div_eq_of_lt (by omega : X-1 < 2*p*e)
  simp [line,indices,hh,sum_filter,term,atIndex]

theorem exact_sum (hx : Even X) (Y D : ℕ) :
    total X Y D = flipped X Y D := by
  refine sum_congr rfl fun e he => sum_congr rfl fun p hp => ?_
  exact sum hx (mem_Icc.mp he).1 hp D

theorem criterion {δ : ℝ} (hd : δ ≤ 1/6) :
    Paper7PowerMain.cubicLaw value 4 δ ↔ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (fun X => total X (cut X ε) (limit X 1)) =o[evens] (fun X => (X:ℝ)) := by
  rw [ProductPoint.criterion (by norm_num : (0:ℝ) < 1) hd]
  refine forall_congr' fun ε => forall_congr' fun _ => forall_congr' fun _ => ?_
  unfold ProductPoint.cancellation
  have he : (fun X => total X (cut X ε) (limit X 1)) =ᶠ[evens]
      (fun X => ProductPoint.remainder 1 X ε) := by
    rw [Filter.EventuallyEq,evens,Filter.eventually_inf_principal]
    exact Eventually.of_forall fun X hx => exact_sum hx _ _
  exact isLittleO_congr he.symm EventuallyEq.rfl

end

#print axioms cardinality
#print axioms sum
#print axioms short
#print axioms exact_sum
#print axioms criterion
end GoldbachZfcReduction.ProductProgression
