import GcdApprox

set_option autoImplicit false
namespace GoldbachZfcReduction.LineWindow
noncomputable section
open Finset Real Filter ReverseRange
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def lo (X p b h D : ℕ) := max D ((X-(p*h+1))/b)
def hi (X p b l : ℕ) := (X-p*(l+1))/b
def mate (X p b d : ℕ) := (X-b*d)/p
def cells (X p b l h D : ℕ) :=
  (Ioc (lo X p b h D) (hi X p b l)).filter (fun d => Nat.ModEq p (b*d) X)
def valid (X p b m D : ℕ) : Prop := b ∣ X-p*m ∧ D < (X-p*m)/b

variable {X p b l h D m d : ℕ}

theorem interval (hb : 0 < b) :
    d ∈ Ioc (lo X p b h D) (hi X p b l) ↔
      D < d ∧ X ≤ p*h + b*d ∧ p*(l+1)+b*d ≤ X := by
  rw [mem_Ioc,lo,hi,max_lt_iff,Nat.div_lt_iff_lt_mul hb,Nat.le_div_iff_mul_le hb,mul_comm d b]
  by_cases hd : D < d
  · have ht := Nat.mul_pos hb (show 0 < d by omega)
    omega
  omega

theorem onLine (hp : 0 < p) (hb : 0 < b) (hd : d ∈ cells X p b l h D) :
    D < d ∧ mate X p b d ∈ Ioc l h ∧ p*mate X p b d + b*d = X := by
  obtain ⟨hw,hr⟩ := mem_filter.mp hd
  obtain ⟨h1,h2,h3⟩ := (interval hb).mp hw
  have hx : b*d ≤ X := by omega
  have he : p * mate X p b d = X-b*d :=
    Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hx).mp hr)
  refine ⟨h1,mem_Ioc.mpr ⟨?_,?_⟩,by omega⟩
  · exact (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm];change p*(l+1) ≤ X-b*d;omega)
  · exact Nat.le_of_mul_le_mul_left (by omega : p*mate X p b d ≤ p*h) hp

theorem back (hp : 0 < p) (hb : 0 < b) (hm : m ∈ Ioc l h)
    (hd : D < d) (he : p*m+b*d = X) :
    d ∈ cells X p b l h D ∧ mate X p b d = m := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
  have hh := Nat.mul_le_mul_left p h2
  have ht := Nat.mul_le_mul_left p (show l+1 ≤ m from h1)
  have hv : X-b*d = p*m := by omega
  refine ⟨mem_filter.mpr ⟨(interval hb).mpr ⟨hd,by omega,by omega⟩,?_⟩,?_⟩
  · exact (Nat.modEq_iff_dvd' (by omega : b*d ≤ X)).mpr (by rw [hv];exact dvd_mul_right ..)
  rw [mate,hv,Nat.mul_div_cancel_left _ hp]

theorem sum_eq (hp : 0 < p) (hb : 0 < b) (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ cells X p b l h D, f (mate X p b d) d) =
      ∑ m ∈ (Ioc l h).filter (fun m => valid X p b m D), f m ((X-p*m)/b) := by
  have hv (d) (hd : d ∈ cells X p b l h D) : X-p*mate X p b d = b*d := by
    have := (onLine hp hb hd).2.2
    omega
  apply sum_bij (fun d _ => mate X p b d)
  · intro d hd
    refine mem_filter.mpr ⟨(onLine hp hb hd).2.1,?_⟩
    rw [valid,hv d hd,Nat.mul_div_cancel_left _ hb]
    exact ⟨dvd_mul_right ..,(onLine hp hb hd).1⟩
  · intro i hi' j hj he
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [← hv i hi',← hv j hj,he]
  · intro m hm
    obtain ⟨hw,hh,ht⟩ := mem_filter.mp hm
    have he := Nat.mul_div_cancel' hh
    have hh' := Nat.mul_pos hb (show 0 < (X-p*m)/b by omega)
    have hr := back (X:=X) hp hb hw ht (by omega)
    exact ⟨_,hr.1,hr.2⟩
  · intro d hd
    rw [hv d hd,Nat.mul_div_cancel_left _ hb]

end

#print axioms interval
#print axioms onLine
#print axioms back
#print axioms sum_eq
end GoldbachZfcReduction.LineWindow
