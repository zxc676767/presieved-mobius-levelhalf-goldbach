import LagShift
import LagMass

set_option autoImplicit false
namespace GoldbachZfcReduction.LagTrim
noncomputable section
open Finset Real Filter LineFlip LineSequence LineMoment DivisorTail LagMoment LagShift LagDegree LineEnergy LineRemote
open scoped Classical

def test (X Y Z R D G : ℕ) (r : ℕ × ℕ) (h i : ℕ) :=
  light (size X Y Z R D r) G (nextD X Y Z R D r i) (nextM X Y Z R D r i) h

def heightAt (X Y Z R D : ℕ) (r : ℕ × ℕ) (i : ℕ) :=
  LagMass.height X (r.1*nextM X Y Z R D r i)

variable {X Y Z R D U i : ℕ} {r : ℕ × ℕ}

theorem per_node (hr : r ∈ rows X Y Z D) (hi : i < size X Y Z R D r) (G : ℕ) :
    (G:ℝ) * ∑ h ∈ Ioc 0 (size X Y Z R D r), penalty (test X Y Z R D G r h i) ≤
      size X Y Z R D r * (3*heightAt X Y Z R D r i) := by
  have hd := Nat.zero_lt_of_lt (spec hr hi).1
  have hm := Nat.zero_lt_of_lt (mem_Ioc.mp (spec hr hi).2.1).1
  apply (density _ G hd hm).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  obtain ⟨h1,h2,h3⟩ := LagIndex.info hr hi
  have ha : 1 ≤ heightAt X Y Z R D r i := LagMass.positive h1
  have hb : tau (nextM X Y Z R D r i) ≤ heightAt X Y Z R D r i :=
    (LagMoment.mono (dvd_mul_left _ _) h1).trans (le_max_left _ _)
  have hc : tau (nextD X Y Z R D r i) ≤ heightAt X Y Z R D r i := by
    apply le_trans _ (le_max_right _ _)
    exact LagMoment.mono (by rw [h3]; exact dvd_mul_left _ _) (Nat.sub_pos_of_lt h2)
  linarith only [ha,hb,hc]

theorem row (hr : r ∈ rows X Y Z D) (hu : U ≤ X) (hw : r.1*r.2 ≤ X) (R J G : ℕ) :
    let N := size X Y Z R D r
    let z := term X Y Z R D (err U) r
    wt r * ((G:ℝ) * |distant N z J - kept N J z (test X Y Z R D G r)|) ≤
      96*X*(log X)^4 * ∑ i ∈ range N, heightAt X Y Z R D r i ^ 3 := by
  let N := size X Y Z R D r
  have h1 : wt r * (N:ℝ) ≤ 2*X := by
    have h0 : r.1*r.2*N ≤ X+r.1*r.2 := span hr R
    unfold wt
    exact_mod_cast (show r.1*r.2*N ≤ 2*X by omega)
  have hp := (wt_pos hr).le
  have ht := LagShift.compare (N:=N) (P:=test X Y Z R D G r) J G
    (fun h i hi => stable hr G h i hi) (term X Y Z R D (err U) r)
  apply (mul_le_mul_of_nonneg_left ht hp).trans
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  let t := heightAt X Y Z R D r i
  have hn : 0 ≤ t := LagMass.hp _ _
  have hz := LagMass.entry hr (mem_range.mp hi) hu
  have hc := per_node hr (mem_range.mp hi) G
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul hc hz (sq_nonneg _) (show 0 ≤ (N:ℝ)*(3*t) by positivity)) hp).trans
  change wt r * (N*(3*t)*(16*(log X)^4*t^2)) ≤ 96*X*(log X)^4*t^3
  convert mul_le_mul_of_nonneg_right h1 (show 0 ≤ 48*(log X)^4*t^3 by positivity) using 1 <;> ring

def trim (X Y Z R D U J G : ℕ) :=
  ∑ r ∈ rows X Y Z D, wt r * kept (size X Y Z R D r) J
    (term X Y Z R D (err U) r) (test X Y Z R D G r)

theorem total (hu : U ≤ X) (hw : ∀ r ∈ rows X Y Z D, r.1*r.2 ≤ X) (R J G : ℕ) :
    (G:ℝ) * |far X Y Z R D U J - trim X Y Z R D U J G| ≤
      192*(X:ℝ)^2*(log X)^4*VaughanDivisors.H X ^ (32:ℕ) := by
  rw [far,trim,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans
  rw [mul_sum]
  apply le_trans (b:=96*X*(log X)^4 * ∑ r ∈ rows X Y Z D,
    ∑ i ∈ range (size X Y Z R D r), heightAt X Y Z R D r i ^ 3)
  · rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    rw [← mul_sub,abs_mul,abs_of_pos (wt_pos hr),mul_left_comm]
    exact row hr hu (hw r hr) R J G
  apply (mul_le_mul_of_nonneg_left (LagMass.total X Y Z R D)
    (show 0 ≤ 96*X*(log X)^4 by positivity)).trans
  exact le_of_eq (by ring)

end

#print axioms per_node
#print axioms row
#print axioms total
end GoldbachZfcReduction.LagTrim
