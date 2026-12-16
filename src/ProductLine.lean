import ProductFlip

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductLine
noncomputable section
open Finset Paper7PrimeRows ProductFlip
open scoped Classical

def d (X p e m : ℕ) := (X-p*m)/e

variable {X Y D e p m a : ℕ}

theorem odd (hx : Even X) (hm : m ∈ support X Y e p D) : Odd m := by
  have hg := (mem_filter.mp (mem_filter.mp hm).1).2
  have hc := (hg.1.coprime_iff_not_dvd.mpr hg.2).of_dvd_right (even_iff_two_dvd.mp hx)
  exact Nat.coprime_two_right.mp hc

theorem step (hx : Even X) (he : 0 < e) (hp : p ∈ active X Y)
    (ha : a ∈ support X Y e p D) (hm : m ∈ support X Y e p D) (hle : a ≤ m) :
    ∃ j : ℕ, m = a+2*e*j ∧ d X p e a = d X p e m + 2*p*j ∧ 2*p*e*j < X := by
  obtain ⟨hda,_,ha',_,ho,_,hc⟩ := arithmetic hx he hp ha
  obtain ⟨hdm,_,hm',_⟩ := arithmetic hx he hp hm
  have hpe := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).1).1
  have hv : e ∣ m-a := by
    apply hpe.symm.dvd_of_dvd_mul_left
    rw [Nat.mul_sub,show p*m-p*a = e*((X-p*a)/e)-e*((X-p*m)/e) by omega]
    rw [← Nat.mul_sub]; exact dvd_mul_right ..
  have ht : 2 ∣ m-a := by
    have ha₁ := Nat.odd_iff.mp (odd hx ha)
    have hm₁ := Nat.odd_iff.mp (odd hx hm)
    omega
  obtain ⟨j,hj⟩ := ((Nat.coprime_two_right.mpr ho).symm.mul_dvd_of_dvd_of_dvd ht hv)
  have hh : m = a+2*e*j := by omega
  have hq : p*m = p*a+2*p*e*j := by rw [hh]; ring
  have hg : d X p e a = d X p e m+2*p*j := by
    unfold d
    apply Nat.eq_of_mul_eq_mul_left he
    rw [mul_add,show e*(2*p*j)=2*p*e*j by ring]
    omega
  have hpos : 0 < e*((X-p*m)/e) := Nat.mul_pos he (by omega)
  exact ⟨j,hh,hg,by omega⟩

theorem determinant (hx : Even X) (he : 0 < e) (hp : p ∈ active X Y)
    (ha : a ∈ support X Y e p D) (hm : m ∈ support X Y e p D) (hle : a ≤ m) :
    ∃ j : ℕ, m = a+2*e*j ∧ m*d X p e a = a*d X p e m+2*X*j := by
  obtain ⟨j,hj,hd,_⟩ := step hx he hp ha hm hle
  have hh : p*a+e*d X p e a = X := (arithmetic hx he hp ha).2.2.1
  refine ⟨j,hj,?_⟩
  calc
    _ = a*(d X p e m + 2*p*j) + 2*e*j*d X p e a := by
      rw [← hd,← add_mul,← hj]
    _ = a*d X p e m + 2*(p*a+e*d X p e a)*j := by ring
    _ = _ := by rw [hh]

theorem singleton (hx : Even X) (he : 0 < e) (hp : p ∈ active X Y) (h : X ≤ 2*p*e) :
    (support X Y e p D).card ≤ 1 := by
  have same : ∀ a ∈ support X Y e p D, ∀ m ∈ support X Y e p D, a ≤ m → a = m := by
    intro a ha m hm hl
    obtain ⟨j,hj,_,hv⟩ := step hx he hp ha hm hl
    have hz : j = 0 := by
      by_contra hh
      exact (not_le.mpr hv) (h.trans (Nat.le_mul_of_pos_right _ (by omega)))
    simpa [hz] using hj.symm
  apply Finset.card_le_one.mpr
  intro a ha m hm
  rcases le_total a m with hl|hl
  · exact same a ha m hm hl
  exact (same m hm a ha hl).symm

end

#print axioms odd
#print axioms step
#print axioms determinant
#print axioms singleton
end GoldbachZfcReduction.ProductLine
