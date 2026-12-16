import LagSelect
import LagSpacing

set_option autoImplicit false
namespace GoldbachZfcReduction.PairLift
noncomputable section
open Finset Real Filter LineFlip LineSequence LineMoment ReverseRange PowerDensities PowerLengths SquareScales LagIndex
open scoped Classical

abbrev Triple := Σ _p : ℕ, Σ _m : ℕ, ℕ

def triples (X Y : ℕ) : Finset Triple :=
  (Ioc Y X).sigma fun p => (Ioc Y (stop X p)).sigma fun m => (X-p*m).divisors

def encode (X Y Z R D : ℕ) (s : Idx) : Triple :=
  ⟨s.1.1,nextM X Y Z R D s.1 s.2,s.1.2⟩

variable {X Y Z R D : ℕ}

theorem into : (nodes X Y Z R D).image (encode X Y Z R D) ⊆ triples X Y := by
  intro t ht
  obtain ⟨⟨r,i⟩,hi,rfl⟩ := mem_image.mp ht
  obtain ⟨hr,hj⟩ := mem_sigma.mp hi
  have hp := (data hr).1
  obtain ⟨h1,_,h2,_⟩ := prime hp
  have hm := ((membership h1.pos h2).mp (spec hr (mem_range.mp hj)).2.1).1
  obtain ⟨_,hl,he⟩ := info hr (mem_range.mp hj)
  exact mem_sigma.mpr ⟨(mem_filter.mp hp).1,mem_sigma.mpr ⟨hm,
    Nat.mem_divisors.mpr ⟨he.symm ▸ dvd_mul_right _ _,(Nat.sub_pos_of_lt hl).ne'⟩⟩⟩

theorem inject : Set.InjOn (encode X Y Z R D) (nodes X Y Z R D : Set Idx) := by
  intro s hs t ht he
  apply LagIndex.inject hs ht
  exact congrArg (fun a : Triple => (⟨a.1*a.2.1,a.1,a.2.2⟩ : Cell)) he

theorem count (X Y Z R D : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ p m, 0 ≤ f p m) :
    ∑ r ∈ rows X Y Z D, ∑ i ∈ range (size X Y Z R D r), f r.1 (nextM X Y Z R D r i) ≤
      ∑ p ∈ Ioc Y X, ∑ m ∈ Ioc Y (stop X p), ((X-p*m).divisors.card:ℝ) * f p m := by
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun a : Triple => f a.1 a.2.1)
    (PairLift.into (X:=X) (Y:=Y) (Z:=Z) (R:=R) (D:=D)) (fun a _ _ => hf ..)
  rw [sum_image PairLift.inject,nodes,triples,sum_sigma,sum_sigma] at hh
  simpa only [encode,sum_sigma,sum_const,nsmul_eq_mul] using hh

def loss (X Y Z R D : ℕ) :=
  ∑ r ∈ rows X Y Z D, ∑ i ∈ range (size X Y Z R D r), removed X (nextM X Y Z R D r i)

theorem bound {B : ℝ} (hb : 0 ≤ B)
    (hB : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ B*root n (1/8))
    (X Y Z R D : ℕ) : loss X Y Z R D ≤ B*root X (1/8)*SplitMass.mass X Y := by
  apply (count X Y Z R D (fun _ m => removed X m) (fun _ m => removed_pos ..)).trans
  rw [SplitMass.mass,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [SplitWeights.interval p X Y hp] at hm
  have ht := (mem_filter.mp hm).2
  have hu := Nat.mul_pos (Nat.zero_lt_of_lt (mem_Ioc.mp hp).1)
    (Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hm).1).1)
  apply mul_le_mul_of_nonneg_right _ (removed_pos ..)
  apply (hB _ (show 0 < X-p*m by omega)).trans
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Nat.sub_le X _)) (by norm_num)) hb

end

#print axioms into
#print axioms inject
#print axioms count
#print axioms bound
end GoldbachZfcReduction.PairLift
