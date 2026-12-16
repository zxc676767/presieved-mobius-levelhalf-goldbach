import VaughanTypeI

set_option autoImplicit false
namespace GoldbachZfcReduction.VaughanIdentity
noncomputable section
open Finset ArithmeticFunction VaughanSieve VaughanBilinear
open scoped ArithmeticFunction Classical

abbrev AF := ArithmeticFunction ℝ
def low (U : ℕ) (f : AF) : AF := ⟨fun n => if n ≤ U then f n else 0, by simp⟩
def high (U : ℕ) (f : AF) := f - low U f
def smallMu (U : ℕ) := low U μ
def smallLambda (V : ℕ) := low V Λ
def mixed (U V : ℕ) := smallMu U * smallLambda V
def longMu (U : ℕ) : AF := high U μ * ζ
def longLambda (V : ℕ) := high V Λ
def c (f : AF) (n : ℕ) := (f n:ℂ)
def prefixSum (f : AF) (i : Index) (y : ℕ) :=
  ∑ n ∈ Icc 1 y, c f n * i.2 n

theorem low_apply (U : ℕ) (f : AF) (n : ℕ) :
    low U f n = if n ≤ U then f n else 0 := rfl

theorem high_apply (U : ℕ) (f : AF) (n : ℕ) :
    high U f n = if U < n then f n else 0 := by
  change f n - low U f n = _
  rw [low_apply]
  split <;> simp [*] <;> split <;> first | omega | simp

/-- Dirichlet convolution identity. Both splitting parameters are arbitrary. -/
theorem decomposition (U V : ℕ) :
    Λ = smallLambda V + smallMu U * ArithmeticFunction.log - mixed U V * ζ +
      longMu U * longLambda V := by
  have he : (μ:AF) * (ζ:AF) * Λ = Λ := by rw [coe_moebius_mul_coe_zeta,one_mul]
  have hf : (μ:AF) * (ζ:AF) * smallLambda V = smallLambda V := by
    rw [coe_moebius_mul_coe_zeta,one_mul]
  rw [← vonMangoldt_mul_zeta,mixed,longMu,longLambda,high,high]
  change Λ = smallLambda V + smallMu U * (Λ * (ζ:AF)) - smallMu U * smallLambda V * (ζ:AF) +
    (((μ:AF) - smallMu U) * (ζ:AF)) * (Λ - smallLambda V)
  linear_combination -he + hf

theorem mixed_support {U V m : ℕ} (hm : U*V < m) : mixed U V m = 0 := by
  rw [mixed,mul_apply]
  refine sum_eq_zero fun z hz => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
  unfold smallMu smallLambda
  rw [low_apply,low_apply]
  split
  · split
    · exact False.elim (hm.not_le (he ▸ Nat.mul_le_mul (by assumption) (by assumption)))
    · rw [mul_zero]
  · rw [zero_mul]

theorem long_support {U m : ℕ} (hm : m ≤ U) : longMu U m = 0 := by
  rw [longMu,coe_mul_zeta_apply]
  refine sum_eq_zero fun j hj => ?_
  have he := Nat.mem_divisors.mp hj
  rw [high_apply,if_neg (not_lt_of_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero he.2) he.1).trans hm))]

theorem convolution (f g : AF) (i : Index) {X y : ℕ} (hy : y ≤ X) :
    prefixSum (f*g) i y = block (Icc 1 X) (Icc 1 X) (c f) (c g) i y := by
  let D := (Icc 1 y).sigma Nat.divisorsAntidiagonal
  let R := ((Icc 1 X) ×ˢ (Icc 1 X)).filter (fun z => z.1*z.2 ≤ y)
  have hv : prefixSum (f*g) i y = ∑ z ∈ D, c f z.2.1 * c g z.2.2 * i.2 z.1 := by
    unfold D prefixSum c
    simp only [mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,sum_sigma]
  have hw : block (Icc 1 X) (Icc 1 X) (c f) (c g) i y =
      ∑ z ∈ R, (c f z.1*i.2 z.1) * (c g z.2*i.2 z.2) := by
    rw [block,show R = _ from rfl]
    unfold R
    rw [sum_filter,sum_product]
  rw [hv,hw]
  apply sum_bij (fun z _ => z.2)
  · intro z hz
    obtain ⟨hr,hz'⟩ := mem_sigma.mp hz
    obtain ⟨he,hp⟩ := Nat.mem_divisorsAntidiagonal.mp hz'
    have hu := (mem_Icc.mp hr).2
    have h1 : 0 < z.2.1 := Nat.pos_of_mul_pos_right (he.symm ▸ Nat.pos_of_ne_zero hp)
    have h2 : 0 < z.2.2 := Nat.pos_of_mul_pos_left (he.symm ▸ Nat.pos_of_ne_zero hp)
    have hs := (he.le.trans hu).trans hy
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨h1,(Nat.le_mul_of_pos_right _ h2).trans hs⟩,
       mem_Icc.mpr ⟨h2,(Nat.le_mul_of_pos_left _ h1).trans hs⟩⟩, he.le.trans hu⟩
  · rintro ⟨n,z⟩ ha ⟨m,w⟩ hb (h : z = w)
    have he : z.1*z.2 = n := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ha).2).1
    have hf : w.1*w.2 = m := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hb).2).1
    subst w n m
    rfl
  · intro z hz
    obtain ⟨hr,hu⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp hr
    have hp := Nat.mul_pos (mem_Icc.mp h1).1 (mem_Icc.mp h2).1
    exact ⟨⟨z.1*z.2,z⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,hu⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hp.ne'⟩⟩,rfl⟩
  · intro z hz
    have he := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hz).2).1
    change c f z.2.1 * c g z.2.2 * i.2 z.1 = _
    rw [← he,Nat.cast_mul,map_mul]
    ring

end

#print axioms low_apply
#print axioms high_apply
#print axioms decomposition
#print axioms mixed_support
#print axioms long_support
#print axioms convolution
end GoldbachZfcReduction.VaughanIdentity
