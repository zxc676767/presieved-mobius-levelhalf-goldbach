import ShiftBridge
import ShiftEnergy

set_option autoImplicit false
namespace GoldbachZfcReduction.PointShift
noncomputable section
open Filter Finset Real DualPairs ShiftFibres ShiftWave DivisorTail QuarterRange
open SquareScales CollarPower ShiftEnergy
open scoped Classical

def term (T : ℕ) (ε : ℝ) (z : Pair) :=
  if cut T ε < rank z then atom (start T) z T else 0

theorem sum_eq (T : ℕ) (ε : ℝ) : ∑ z ∈ domain T, term T ε z = ShiftBridge.bare T ε T := rfl

variable {T : ℕ}

theorem divisor_mass (T : ℕ) :
    ∑ z ∈ domain T, tau (T-index z)^2 ≤ 2 * (T * VaughanDivisors.H T ^ 3) := by
  let s := (domain T).filter fun z => index z < T
  have he : ∑ z ∈ domain T, tau (T-index z)^2 = ∑ z ∈ s, tau (T-index z)^2 := by
    symm
    refine sum_subset (filter_subset _ _) fun z hz hh => ?_
    have hu : T ≤ index z := le_of_not_gt fun h => hh (mem_filter.mpr ⟨hz,h⟩)
    simp [Nat.sub_eq_zero_of_le hu,tau]
  have h : ∀ z ∈ s, T-index z ∈ Icc 1 T := by
    intro z hz
    have hx := (mem_filter.mp hz).2
    exact mem_Icc.mpr ⟨by omega,Nat.sub_le _ _⟩
  rw [he,← sum_fiberwise_of_maps_to h]
  apply le_trans _ (mul_le_mul_of_nonneg_left (VaughanDivisors.square T) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  let u := s.filter fun z => T-index z = n
  have hs : u ⊆ fibre (domain T) (T-n) := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hg,hh⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hg,by omega⟩
  have hc : (u.card:ℝ) ≤ 2 := by exact_mod_cast (card_le_card hs).trans (two (Subset.refl (domain T)) (T-n))
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  exact le_of_eq (sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2])

theorem square (T : ℕ) (ε : ℝ) : ∑ z ∈ domain T, (term T ε z)^2 ≤ 2*budget T := by
  unfold budget
  rw [← mul_assoc 2]
  apply le_trans _ (mul_le_mul_of_nonneg_right (divisor_mass T) (by positivity : 0 ≤ (log T)^4))
  rw [sum_mul]
  refine sum_le_sum fun z hz => ?_
  have hl := log_natCast_nonneg T
  have ht : 0 ≤ tau (T-index z) := by unfold tau; positivity
  have hv : |term T ε z| ≤ log T * (tau (T-index z) * log T) := by
    unfold term atom
    split
    · rw [abs_mul,abs_of_nonneg (log_natCast_nonneg _)]
      exact mul_le_mul (log_le_log (by exact_mod_cast (mem_filter.mp hz).2.2.1.pos)
        (by exact_mod_cast second z hz)) (point (Nat.sub_le _ _) _) (abs_nonneg _) hl
    rw [abs_zero]
    positivity
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans (le_of_eq (by ring))

def close (R : ℕ) (z w : Pair) : Prop :=
  (index w ≤ index z + R ∧ index z ≤ index w + R) ∨ ¬ Nat.Coprime (index w) (index z)

def group (T R : ℕ) (z : Pair) := (domain T).filter (close R z)

theorem symmetry (R : ℕ) (z w : Pair) : close R z w ↔ close R w z := by
  rw [close,close,Nat.coprime_comm]
  tauto

theorem degree (hl : 0 < log T) (R : ℕ) {z : Pair} (hz : z ∈ domain T) :
    ((group T R z).card:ℝ) ≤ (2*R+1:ℝ)*2 + 8*T/root T (1/4) := by
  have hs : group T R z ⊆ ShiftFibres.near (domain T) (index z) R ∪ ShiftBad.bad T (index z) := by
    intro w hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    rw [mem_union]
    rcases he with h|h
    · exact Or.inl (mem_filter.mpr ⟨hw,h⟩)
    obtain ⟨_,hp,hm,_⟩ := mem_filter.mp hw
    right
    refine mem_filter.mpr ⟨hw,?_⟩
    by_contra hh
    exact h (Nat.coprime_mul_iff_left.mpr ⟨hp.coprime_iff_not_dvd.mpr (not_or.mp hh).1,
      hm.coprime_iff_not_dvd.mpr (not_or.mp hh).2⟩)
  have hx := mem_Icc.mp (extent hz).1
  have hp : 0 < T := lt_of_lt_of_le hx.1 hx.2
  have hh := (card_le_card hs).trans (card_union_le _ _)
  apply (Nat.cast_le.mpr hh).trans
  rw [Nat.cast_add]
  exact add_le_add (by exact_mod_cast thin (Subset.refl (domain T)) (index z) R)
    ((le_div_iff₀ (by unfold root; positivity)).mpr (ShiftBad.number hx.1 hx.2 hl))

end

#print axioms sum_eq
#print axioms divisor_mass
#print axioms square
#print axioms symmetry
#print axioms degree
end GoldbachZfcReduction.PointShift
