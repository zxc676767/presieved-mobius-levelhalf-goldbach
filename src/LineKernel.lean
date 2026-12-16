import LineExact

set_option autoImplicit false
namespace GoldbachZfcReduction.LineKernel
noncomputable section
open Finset Real Filter LineFlip LineSequence ReverseRange
open ArithmeticFunction (moebius isMultiplicative_moebius moebius_eq_zero_of_not_squarefree moebius_sq_eq_one_of_squarefree)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def reduced (d p h : ℕ) : ℤ :=
  let g := d.gcd h
  let a := d/g
  let c := a+p*(h/g)
  if Squarefree g ∧ g.Coprime (a*c) then moebius (a*c) else 0

theorem cancel {a c : ℕ} (hc : a.Coprime c) (g : ℕ) :
    moebius (g*a) * moebius (g*c) =
    if Squarefree g ∧ g.Coprime (a*c) then moebius (a*c) else 0 := by
  split
  · rename_i h
    obtain ⟨ha,hc'⟩ := Nat.coprime_mul_iff_right.mp h.2
    rw [isMultiplicative_moebius.map_mul_of_coprime ha,
      isMultiplicative_moebius.map_mul_of_coprime hc',
      isMultiplicative_moebius.map_mul_of_coprime hc,mul_mul_mul_comm,← sq,
      moebius_sq_eq_one_of_squarefree h.1,one_mul]
  · rename_i hn
    by_cases h1 : Squarefree (g*a)
    · have hg := Nat.coprime_of_squarefree_mul h1
      have h2 : ¬Squarefree (g*c) := fun h => hn ⟨(Nat.squarefree_mul hg).mp h1 |>.1,
        Nat.coprime_mul_iff_right.mpr ⟨hg,Nat.coprime_of_squarefree_mul h⟩⟩
      rw [moebius_eq_zero_of_not_squarefree h2,mul_zero]
    rw [moebius_eq_zero_of_not_squarefree h1,zero_mul]

theorem common {d p : ℕ} (hc : d.Coprime p) (h : ℕ) :
    d.gcd (d+p*h) = d.gcd h := by
  apply Nat.dvd_antisymm
  · have h1 := Nat.gcd_dvd_left d (d+p*h)
    have h2 := Nat.gcd_dvd_right d (d+p*h)
    exact Nat.dvd_gcd h1 ((hc.of_dvd_left h1).dvd_of_dvd_mul_left (by
      simpa using Nat.dvd_sub (Nat.le_add_right d (p*h)) h2 h1))
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    (dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _))

theorem product {d p : ℕ} (hd : 0 < d) (hc : d.Coprime p) (h : ℕ) :
    moebius d * moebius (d+p*h) = reduced d p h := by
  let g := d.gcd h
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have he : g*(d/g+p*(h/g)) = d+p*h := by
    rw [mul_add,mul_left_comm g p,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  have ht := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left (d+p*h) hd)
  rw [common hc h] at ht
  have hv : (d+p*h)/g = d/g+p*(h/g) := by
    exact (congrArg (fun n => n/g) he.symm).trans (Nat.mul_div_cancel_left _ hg)
  have hh := cancel (a:=d/g) (c:=d/g+p*(h/g)) (by rw [← hv];exact ht) g
  rw [he,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hh
  exact hh

theorem pair {X Y Z R D i h : ℕ} {r : ℕ × ℕ} (hr : r ∈ rows X Y Z D)
    (hi : i ∈ range (size X Y Z R D r-h)) :
    let d := nextD X Y Z R D r
    (d i).gcd (d (i+h)) = (d i).gcd h ∧
      moebius (d i) * moebius (d (i+h)) = reduced (d i) r.1 h := by
  have hi' : i < size X Y Z R D r := by rw [mem_range] at hi;omega
  have he := spec hr hi'
  have hc : (nextD X Y Z R D r i).Coprime r.1 :=
    LineFlip.co (data hr).1 (d:=r.2) (m:=nextM X Y Z R D r i) (by rw [mul_comm _ r.2];exact he.2.2)
  dsimp only
  rw [(LineExact.determinant hr hi).1]
  exact ⟨common hc h,product (Nat.zero_lt_of_lt he.1) hc h⟩

end

#print axioms cancel
#print axioms common
#print axioms product
#print axioms pair
end GoldbachZfcReduction.LineKernel
