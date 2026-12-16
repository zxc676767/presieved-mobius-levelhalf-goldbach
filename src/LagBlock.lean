import LagGroup
import LagResidue
import LagTail

set_option autoImplicit false
namespace GoldbachZfcReduction.LagBlock
noncomputable section
open Finset Real Filter LagGroup LagResidue LineFlip LineKernel LineQuadratic LineSequence LineMoment LagShift LagTrim
open scoped Classical

def baseA (d p g : ℕ) := (d+p*start d p g)/g

def group (d p M h G : ℕ) (w : ℕ → ℝ) :=
  ∑ g ∈ factors G p h, ∑ j ∈ range (len d p g M),
    (kernel p g (h/g) (baseA d p g+p*j):ℝ) * w (idx d p g j)

theorem group_eq {d p M : ℕ} (hd : ∀ i < M, 0 < d+p*i ∧ (d+p*i).Coprime p)
    (h G : ℕ) (w : ℕ → ℝ) :
    group d p M h G w =
      ∑ i ∈ range M, (↑(if (d+p*i).gcd h ≤ G then reduced (d+p*i) p h else 0):ℝ) * w i := by
  symm
  calc
    _ = ∑ i ∈ range M, ∑ g ∈ factors G p h,
        if g ∣ d+p*i then (kernel p g (h/g) ((d+p*i)/g):ℝ) * w i else 0 := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨h1,h2⟩ := hd i (mem_range.mp hi)
      rw [← LagGroup.split h1 h2 G h,Int.cast_sum,sum_mul]
      refine sum_congr rfl fun g _ => ?_
      split <;> simp
    _ = _ := by
      rw [sum_comm,group]
      refine sum_congr rfl fun g hg => ?_
      obtain ⟨hf,_,_,hc⟩ := mem_filter.mp hg
      have hp : 0 < g := (mem_Icc.mp hf).1
      rw [LagResidue.sum_eq hp hc d M (fun i => (kernel p g (h/g) ((d+p*i)/g):ℝ) * w i)]
      refine sum_congr rfl fun j _ => ?_
      dsimp only
      rw [linear hp,baseA]

def gate (X Y Z R D U G : ℕ) (r : ℕ × ℕ) (h i : ℕ) :=
  if size X Y Z R D r < h*G ∧ (nextM X Y Z R D r i).gcd h ≤ G then
    stripped X Y Z R D U r i * stripped X Y Z R D U r (i+h) else 0

def part (X Y Z R D U G : ℕ) (r : ℕ × ℕ) (h : ℕ) :=
  group (nextD X Y Z R D r 0) r.1 (size X Y Z R D r-h) h G (gate X Y Z R D U G r h)

variable {X Y Z R D h i : ℕ} {r : ℕ × ℕ}

theorem origin (X Y Z R D : ℕ) (r : ℕ × ℕ) (i : ℕ) :
    nextD X Y Z R D r 0+r.1*i = nextD X Y Z R D r i := by
  simp only [nextD,LineOrigin.point,mul_zero,add_zero]

theorem admissible (hr : r ∈ rows X Y Z D) (hi : i < size X Y Z R D r-h) :
    0 < nextD X Y Z R D r i ∧ (nextD X Y Z R D r i).Coprime r.1 := by
  have hh := spec hr (show i < size X Y Z R D r by omega)
  exact ⟨Nat.zero_lt_of_lt hh.1,LineFlip.co (data hr).1 (d:=r.2)
    (m:=nextM X Y Z R D r i) (by rw [mul_comm _ r.2];exact hh.2.2)⟩

theorem identity (hr : r ∈ rows X Y Z D) (R U G h : ℕ) :
    part X Y Z R D U G r h =
      slice (size X Y Z R D r) (term X Y Z R D (err U) r) (test X Y Z R D G r) h := by
  have hh (i) (hi : i < size X Y Z R D r-h) :
      0 < nextD X Y Z R D r 0+r.1*i ∧ (nextD X Y Z R D r 0+r.1*i).Coprime r.1 := by
    rw [origin]
    exact admissible hr hi
  rw [part,group_eq hh,LagShift.slice]
  refine sum_congr rfl fun i hi => ?_
  rw [origin,← LineQuadratic.entry hr hi,LineQuadratic.quad,gate,LagTrim.test,LagDegree.light]
  by_cases ha : size X Y Z R D r < h*G <;>
    by_cases hb : (nextD X Y Z R D r i).gcd h ≤ G <;>
    by_cases hc : (nextM X Y Z R D r i).gcd h ≤ G <;>
    simp [ha,hb,hc,mul_assoc]

end

#print axioms group_eq
#print axioms origin
#print axioms admissible
#print axioms identity
end GoldbachZfcReduction.LagBlock
