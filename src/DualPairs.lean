import DualLevel

set_option autoImplicit false
namespace GoldbachZfcReduction.DualPairs
noncomputable section
open Finset Filter Real PowerLengths Paper7PrimeRows SquareScales CollarPower
open RoughThin PowerWindow DualLevel WeightedPan
open scoped Classical

abbrev Pair := Σ _ : ℕ, ℕ

def box (T : ℕ) : Finset Pair :=
    (Icc 1 T).sigma fun p => Icc 1 (T/p)

def domain (T : ℕ) :=
    (box T).filter fun z => z.1.Prime ∧ z.2.Prime ∧ Odd z.1 ∧ Odd z.2 ∧
      root T (1/4) ≤ z.1 ∧ root T (1/4) ≤ z.2

def rows (X Y : ℕ) : Finset Pair :=
    (active X Y).sigma fun p => (Ioc Y (stop X p)).filter (good X)

def band (ε : ℝ) (p m X : ℕ) := cut X ε < p ∧ cut X ε < m ∧ p*m+2 ≤ X

variable {T X Y p m : ℕ}

theorem box_count (T : ℕ) : ((domain T).card:ℝ) ≤ T*(1+log T) := by
  apply le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
  rw [box,card_sigma,Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (DivisorTail.harmonic T) (Nat.cast_nonneg (α:=ℝ) T))
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact MertensBounds.quotient_le T p

theorem second (z : Pair) (hz : z ∈ domain T) : z.2 ≤ T :=
  (mem_Icc.mp (mem_sigma.mp (mem_filter.mp hz).1).2).2.trans (Nat.div_le_self _ _)

theorem mem_rows (z : Pair) :
    z ∈ rows X Y ↔ Y < z.1 ∧ Y < z.2 ∧ z.1*z.2+2 ≤ X ∧
      z.1.Prime ∧ z.2.Prime ∧ ¬ z.1 ∣ X ∧ ¬ z.2 ∣ X := by
  obtain ⟨p,m⟩ := z
  change (Sigma.mk p m : Pair) ∈ rows X Y ↔ Y < p ∧ Y < m ∧ p*m+2 ≤ X ∧
      p.Prime ∧ m.Prime ∧ ¬ p ∣ X ∧ ¬ m ∣ X
  rw [rows,mem_sigma]
  dsimp only
  constructor
  · rintro ⟨hp,hm⟩
    obtain ⟨hh,hp'⟩ := PowerLift.extent hp (mem_filter.mp hm).1
    obtain ⟨hi,hg⟩ := mem_filter.mp hm
    exact ⟨(bounds hp).1,(mem_Ioc.mp hi).1,by omega,(bounds hp).2.1,hg.1,(mem_filter.mp hp).2.2,hg.2⟩
  · rintro ⟨h1,h2,h3,hp,hm,hp',hm'⟩
    have ht : p*m ≤ X-2 := by omega
    have hu : p ≤ dual X Y := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
      ((Nat.mul_le_mul_left p h2).trans ht)
    have hv : m ≤ stop X p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [Nat.mul_comm])
    exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,hu⟩,hp,hp'⟩,mem_filter.mpr ⟨mem_Ioc.mpr ⟨h2,hv⟩,hm,hm'⟩⟩

theorem cover (hg : Good X Y) (hy : ⌊root X (1/3)⌋₊ ≤ Y) (hx : X ≤ T) (ht : T ≤ 2*X) :
    rows X Y ⊆ domain T := by
  intro z hz
  obtain ⟨hp,hm,hb,h1,h2,_,_⟩ := (mem_rows z).mp hz
  obtain ⟨h3,h4⟩ := large hg ht hx hy hp h1
  obtain ⟨h5,h6⟩ := large hg ht hx hy hm h2
  have huv : z.1*z.2 ≤ T := by omega
  have hvt := (Nat.le_mul_of_pos_right z.1 h2.pos).trans huv
  have hu : z.2 ≤ T/z.1 := (Nat.le_div_iff_mul_le h1.pos).mpr (by rwa [Nat.mul_comm])
  exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_Icc.mpr ⟨h1.pos,hvt⟩,mem_Icc.mpr ⟨h2.pos,hu⟩⟩,
    h1,h2,h4,h6,h3,h5⟩

end

#print axioms box_count
#print axioms second
#print axioms mem_rows
#print axioms cover
end GoldbachZfcReduction.DualPairs
