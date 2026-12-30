/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorMovingPrincipal

/-! # Horizontal divisors in a family over a curve

Elements of the function field of the base are integral at every horizontal
divisor. The only horizontal contribution of an equation of a section
multiplied by a constant symbol comes from the section itself.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Moving

variable {T : Type u} [CommRing T] [IsDomain T] [IsNoetherianRing T]
    (p : HeightOnePrime T) {n : ℕ} {d : T}

local notation "F" => FractionRing T

open scoped nonZeroDivisors

variable {S : Type u} [CommRing S] [IsDomain S]
    (E : Type u) [Field E] [Algebra S E] [IsFractionRing S E]
    (i : S →+* T) (hp : p.val.asIdeal.comap i = ⊥)

include hp in
omit [IsNoetherianRing T] [IsDomain T] in
theorem constant_isUnit (z : S⁰) :
    IsUnit (((algebraMap T (At p)).comp i) z) := by
  apply (IsLocalization.AtPrime.isUnit_to_map_iff (At p) p.val.asIdeal _).mpr
  apply Ideal.mem_primeCompl_iff.mpr
  intro hz
  have h : (z : S) ∈ p.val.asIdeal.comap i := hz
  rw [hp, Ideal.mem_bot] at h
  exact nonZeroDivisors.ne_zero z.property h

/-- Constants as functions regular at the generic point of a horizontal divisor. -/
def localConstant : E →+* At p :=
  IsLocalization.lift (constant_isUnit p i hp)

omit [IsNoetherianRing T] [IsDomain T] in
theorem localConstant_apply (x : S) :
    localConstant p E i hp (algebraMap S E x) = algebraMap T (At p) (i x) :=
  IsLocalization.lift_eq _ _

variable {E} (j : E →+* FractionRing T)
    (hj : ∀ a : S, j (algebraMap S E a) = algebraMap T (FractionRing T) (i a))

include hj hp in
omit [IsNoetherianRing T] in
theorem factor_constant :
    j = (algebraMap (At p) F).comp (localConstant p E i hp) := by
  apply IsFractionRing.ringHom_ext (A := S)
  intro a
  rw [hj, RingHom.comp_apply, localConstant_apply]
  exact IsScalarTower.algebraMap_apply T (At p) F _

include hj hp in
theorem divisorResidue_horizontal (hd : d ≠ 0) (h : d ∉ p.val.asIdeal)
    (z : K E (n + 1)) :
    divisorResidue p (n + 1) (prepend (fractionUnit hd) (map j (n + 1) z)) = 0 := by
  rw [factor_constant p i hp j hj, map_comp, AddMonoidHom.comp_apply]
  exact divisorResidue_of_map p hd h _

include hj in
theorem divisorResidue_section (hd : d ≠ 0) (h : Ideal.span {d} = p.val.asIdeal)
    (z : K E n) :
    divisorResidue p n (prepend (fractionUnit hd) (map j n z)) =
      map ((residue (At p)).comp (localConstant p E i hp)) n z := by
  rw [factor_constant p i hp j hj, map_comp, map_comp, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, divisorResidue_principal p hd h]

end AlgebraicGeometry.RingMilnor.Surface.Moving
