import TriRow
import TriFactor

set_option autoImplicit false
namespace GoldbachZfcReduction.TriCollapse
noncomputable section
open Finset Real Filter TriRow TriFactor LineFlip WeightedPan
open scoped Classical

def boxes (X D p : ℕ) := (Icc 1 (dual X D)).filter fun b => b.Coprime p

variable {X Y Z D R p m n b t : ℕ}

theorem atom_product (h : n < m) (X D p b : ℕ) :
    (b:ℤ)*(atom X D p b m * atom X D p b n) =
      if b ∣ (X-p*m).gcd (X-p*n) then charge D (X-p*m) (X-p*n) b else 0 := by
  have hl : (X-p*m)/b ≤ (X-p*n)/b :=
    Nat.div_le_div_right (Nat.sub_le_sub_left (Nat.mul_le_mul_left p h.le) X)
  have hc : b ∣ (X-p*m).gcd (X-p*n) ↔ b ∣ X-p*m ∧ b ∣ X-p*n :=
    ⟨fun hb => ⟨dvd_trans hb (Nat.gcd_dvd_left _ _),dvd_trans hb (Nat.gcd_dvd_right _ _)⟩,
      fun hb => Nat.dvd_gcd hb.1 hb.2⟩
  simp only [atom,LineWindow.valid,hc,charge]
  by_cases ha : D < (X-p*m)/b
  · have he := ha.trans_le hl
    by_cases hi : b ∣ X-p*m <;> by_cases hj : b ∣ X-p*n <;> simp [hi,hj,ha,he]
  simp [ha]

theorem inside (hp : p ∈ primes X Y Z) (hm : m ∈ mates X Y Z R p t)
    (hb : b ∣ X-p*m) (hd : D < (X-p*m)/b) : b ∈ boxes X D p := by
  have hh := range_info hp hm
  have ha := hh.2.2.2.1
  have ht := hh.2.2.2.2.1
  have hw : 0 < X-p*m := by omega
  have he : b*((X-p*m)/b) = X-p*m := Nat.mul_div_cancel' hb
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hb hw,?_⟩,
    LineFlip.co (mem_filter.mp hp).1 (d:=(X-p*m)/b) (m:=m) (by omega)⟩
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos D)).mpr
  exact (Nat.mul_le_mul_left b hd).trans (by omega)

theorem collect (hp : p ∈ primes X Y Z) (hm : m ∈ mates X Y Z R p t) (h : n < m) (D : ℕ) :
    (∑ b ∈ boxes X D p, (b:ℤ)*(atom X D p b m * atom X D p b n)) =
      signed D (X-p*m) (X-p*n) := by
  have ha : 0 < X-p*m := Nat.zero_lt_of_lt (range_info hp hm).2.2.2.2.2.1
  have hw := Nat.gcd_pos_of_pos_left (X-p*n) ha
  rw [← factor ha]
  simp_rw [atom_product h]
  rw [← sum_filter]
  apply sum_subset
  · intro b hb
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hb).2,hw.ne'⟩
  intro b hb hn
  have hg := (Nat.mem_divisors.mp hb).1
  have hd : ¬ D < (X-p*m)/b := fun hv =>
    hn (mem_filter.mpr ⟨inside hp hm (dvd_trans hg (Nat.gcd_dvd_left _ _)) hv,hg⟩)
  exact if_neg hd

end

#print axioms atom_product
#print axioms inside
#print axioms collect
end GoldbachZfcReduction.TriCollapse
