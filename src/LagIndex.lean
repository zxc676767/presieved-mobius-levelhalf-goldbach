import LagMoment

set_option autoImplicit false
namespace GoldbachZfcReduction.LagIndex
noncomputable section
open Finset Real Filter LineFlip LineSequence LineMoment DivisorTail LagMoment ReverseRange
open scoped Classical

abbrev Idx := Σ _r : ℕ × ℕ, ℕ
abbrev Cell := Σ _n : ℕ, ℕ × ℕ

def nodes (X Y Z R D : ℕ) : Finset Idx :=
  (rows X Y Z D).sigma fun r => range (size X Y Z R D r)

def cells (X : ℕ) : Finset Cell :=
  (Ioo 0 X).sigma fun n => n.divisors ×ˢ (X-n).divisors

def index (X Y Z R D : ℕ) (s : Idx) : Cell :=
  ⟨s.1.1 * nextM X Y Z R D s.1 s.2,s.1⟩

variable {X Y Z R D : ℕ} {r : ℕ × ℕ} {i : ℕ}

theorem info (hr : r ∈ rows X Y Z D) (hi : i < size X Y Z R D r) :
    let n := r.1 * nextM X Y Z R D r i
    0 < n ∧ n < X ∧ X-n = r.2 * nextD X Y Z R D r i := by
  obtain ⟨hd,hm,he⟩ := spec hr hi
  have hp := (prime (data hr).1).1.pos
  have hb : 0 < r.2 := (mem_Icc.mp (data hr).2.1).1
  have hx := Nat.mul_pos hb (Nat.zero_lt_of_lt hd)
  exact ⟨Nat.mul_pos hp (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1),by omega,by omega⟩

theorem into : (nodes X Y Z R D).image (index X Y Z R D) ⊆ cells X := by
  intro s hs
  obtain ⟨⟨r,i⟩,hi,rfl⟩ := mem_image.mp hs
  obtain ⟨hr,hi⟩ := mem_sigma.mp hi
  obtain ⟨h1,h2,he⟩ := info hr (mem_range.mp hi)
  refine mem_sigma.mpr ⟨mem_Ioo.mpr ⟨h1,h2⟩,mem_product.mpr ⟨?_,?_⟩⟩
  · exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,h1.ne'⟩
  · exact Nat.mem_divisors.mpr ⟨he.symm ▸ dvd_mul_right _ _,(Nat.sub_pos_of_lt h2).ne'⟩

theorem inject : Set.InjOn (index X Y Z R D) (nodes X Y Z R D : Set Idx) := by
  rintro ⟨r,i⟩ hi ⟨s,j⟩ hj he
  have hr : r=s := congrArg (fun a : Cell => a.2) he
  subst s
  obtain ⟨hr,h1⟩ := mem_sigma.mp hi
  have h2 := (mem_sigma.mp hj).2
  have hin := (info hr (mem_range.mp h1)).2.2
  have hjn := (info hr (mem_range.mp h2)).2.2
  have heq : r.1*nextM X Y Z R D r i = r.1*nextM X Y Z R D r j := congrArg Sigma.fst he
  have he' := hin.symm.trans ((congrArg (fun m => X-m) heq).trans hjn)
  have hd := Nat.eq_of_mul_eq_mul_left (show 0 < r.2 from (mem_Icc.mp (data hr).2.1).1) he'
  have hij : i = j := LineOrigin.inject (prime (data hr).1).1.pos X r.2 _ hd
  rw [hij]

theorem bound (X Y Z R D : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ r ∈ rows X Y Z D, ∑ i ∈ range (size X Y Z R D r), f (r.1 * nextM X Y Z R D r i) ≤
      ∑ n ∈ Ioo 0 X, tau n * tau (X-n) * f n := by
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun a : Cell => f a.1)
    (into (X:=X) (Y:=Y) (Z:=Z) (R:=R) (D:=D)) (fun a _ _ => hf a.1)
  rw [sum_image inject,nodes,cells,sum_sigma,sum_sigma] at hh
  simpa only [index,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,tau] using hh

end

#print axioms info
#print axioms into
#print axioms inject
#print axioms bound
end GoldbachZfcReduction.LagIndex
