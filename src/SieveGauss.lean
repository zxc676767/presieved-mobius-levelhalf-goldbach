import SieveFarey
import Paper4Spectrum
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.DirichletCharacter.GaussSum

set_option autoImplicit false
namespace GoldbachZfcReduction.SieveGauss
noncomputable section
open Finset DirichletCharacter SieveFarey SievePolynomial ReflectionWave
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem inv_conj (χ : DirichletCharacter ℂ q) (x : ZMod q) : χ⁻¹ x = conj (χ x) := by
  by_cases h : IsUnit x
  · obtain ⟨a,rfl⟩ := h
    rw [MulChar.inv_apply_eq_inv']
    have he : χ a * conj (χ a) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit_norm_eq_one]
      simp
    exact inv_eq_of_mul_eq_one_right he
  · rw [MulChar.map_nonunit χ h,MulChar.map_nonunit χ⁻¹ h,map_zero]

/- Fourier inversion at -1, valid for conductor one as well. -/
theorem magnitude {χ : DirichletCharacter ℂ q} (h : IsPrimitive χ) :
    ‖gaussSum χ ZMod.stdAddChar‖^2 = (q:ℝ) := by
  let G := gaussSum χ ZMod.stdAddChar
  have hsum : (∑ j : ZMod q, ZMod.stdAddChar j * χ⁻¹ (-j)) = conj G := by
    unfold G gaussSum
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun j => ?_
    change _ = conj (χ (-j) * ZMod.stdAddChar (-j))
    rw [inv_conj,map_mul,AddChar.map_neg_eq_conj]
    simp [mul_comm]
  have he := congrFun (ZMod.dft_dft (χ : ZMod q → ℂ)) (-1)
  rw [ZMod.dft_apply] at he
  simp only [h.fourierTransform_eq_inv_mul_gaussSum,neg_neg,mul_neg_one,
    smul_eq_mul,map_one,mul_one,← mul_assoc,← sum_mul] at he
  rw [hsum,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_natCast] using he)

theorem exponential (n : ℕ) (u : (ZMod q)ˣ) :
    phase (n * coord ⟨q,u⟩) = ZMod.stdAddChar ((n:ZMod q)*(u:ZMod q)) := by
  have h : ZMod.stdAddChar (((n*(u:ZMod q).val:ℕ):ZMod q)) =
      Complex.exp (2*Real.pi*Complex.I*((n*(u:ZMod q).val:ℕ):ℂ)/q) := by
    simpa only [Int.cast_natCast] using ZMod.stdAddChar_coe (N:=q) (↑(n*(u:ZMod q).val):ℤ)
  rw [Nat.cast_mul,ZMod.natCast_zmod_val] at h
  rw [h,phase,coord,num]
  dsimp
  push_cast
  congr 1
  ring

theorem transfer {χ : DirichletCharacter ℂ q} (hχ : IsPrimitive χ) (n : ℕ) :
    (∑ u : (ZMod q)ˣ, phase (n * coord ⟨q,u⟩) * χ u) =
      conj (χ n)*gaussSum χ ZMod.stdAddChar := by
  rw [← inv_conj,← gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ]
  unfold gaussSum
  refine Fintype.sum_of_injective Units.val Units.ext _ _ ?_ ?_
  · intro x hx
    have hu : ¬IsUnit x := by rintro ⟨u,rfl⟩; exact hx ⟨u,rfl⟩
    rw [MulChar.map_nonunit χ hu,zero_mul]
  · intro u
    rw [exponential,AddChar.mulShift_apply,mul_comm]

theorem transformed (s : Finset ℕ) (a : ℕ → ℂ) {χ : DirichletCharacter ℂ q}
    (hχ : IsPrimitive χ) :
    Paper4Spectrum.hat (fun u : (ZMod q)ˣ => poly s (fun n => conj (a n)) (coord ⟨q,u⟩)) χ =
      conj (∑ n ∈ s, a n * χ n) * gaussSum χ ZMod.stdAddChar := by
  simp only [Paper4Spectrum.hat,poly,sum_mul,map_sum,map_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp only [mul_assoc]
  rw [← mul_sum,transfer hχ]

end

#print axioms inv_conj
#print axioms magnitude
#print axioms exponential
#print axioms transfer
#print axioms transformed
end GoldbachZfcReduction.SieveGauss
