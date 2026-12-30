/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ComparisonRay
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ArithmeticTransition
public import Nyll.ProCGroups.InverseSystems.AdditiveQuotientLimits

/-! # The Kato–Saito group of an open in a ring of integers

The comparison uses the naturality of the connecting homomorphism for
each pair of ideals. It requires no restrictions on the infinite places. -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory IsDedekindDomain ProCGroups.InverseSystems
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.KatoSaito

open Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open RayClass

variable (U : (Spec (CommRingCat.of (𝓞 K))).Opens)

local notation "P" => places K (U : Set (Spec (CommRingCat.of (𝓞 K))))
local notation "BI" => BoundaryIdeal K P

variable (hU : (U : Set (Spec (CommRingCat.of (𝓞 K)))).Nonempty)

local notation "S" => integerClassSystem K U hU 1
local notation "M" => modulusSystem K P
local notation "R" => raySystem K P
local notation "D" => Additive (InverseSystem.inverseLimit (modulusSystem K P))

attribute [local instance] instAddCommGroupAddInverseLimit

theorem arithmeticStage_compatible : (S).CompatibleMaps (fun i => arithmeticStage K U hU i) := by
  intro i j hij
  funext x
  let I := OrderDual.ofDual i
  let J := OrderDual.ofDual j
  let y := (M).projection j x.toMul
  refine (transition_arithmeticEquiv K J.val J.property.1 (L := I.val) hij I.property.1
    (Additive.ofMul y)).trans ?_
  exact congrArg (fun b => arithmeticEquiv K I.val I.property.1 (Additive.ofMul b))
    ((M).projection_compatible x.toMul i j hij)

theorem arithmeticStage_separates (x : D) (hx : ∀ i, arithmeticStage K U hU i x = 0) :
    x = 0 := by
  refine Additive.toMul.injective ((M).ext fun i => ?_)
  let I := OrderDual.ofDual i
  let a := arithmeticEquiv K I.val I.property.1
  have ha : a (Additive.ofMul ((M).projection i x.toMul)) = 0 := hx i
  exact congrArg Additive.toMul (a.injective (ha.trans (map_zero a).symm))

theorem compact_arithmeticLimit : CompactSpace D :=
  (M).instCompactSpaceInverseLimit

/-- The limit of divisor quotients and the cohomological class group
with exactly the same ideal indices. -/
def indexedArithmeticEquiv : D ≃ₜ+ (S).inverseLimit := by
  letI : CommGroup (M).inverseLimit :=
    { instGroupInverseLimit (M) with
      mul_comm x y := by
        refine (M).ext fun i => ?_
        let J := OrderDual.ofDual i
        let a := arithmeticEquiv K J.val J.property.1
        let b := Additive.ofMul ((M).projection i x)
        let c := Additive.ofMul ((M).projection i y)
        have h : b + c = c + b := by
          apply a.injective
          rw [map_add, map_add, add_comm]
        exact congrArg Additive.toMul h }
  have : CompactSpace D := compact_arithmeticLimit K U
  have h := arithmeticStage_compatible K U hU
  exact (S).addEquivOfSeparating (G := D) (arithmeticStage K U hU) h
    (arithmeticStage_surjective K U hU) (arithmeticStage_separates K U hU)

/-- The inverse limit of arithmetic divisor classes computes the full
Kato–Saito group for an arbitrary nonempty open of a ring of integers. -/
def arithmeticLimitEquiv : D ≃ₜ+ classGroup U 1 :=
  (indexedArithmeticEquiv K U hU).trans (integerReindexEquiv K U hU 1).symm

theorem projection_arithmeticLimitEquiv (I : BI) (x : D) :
    projection U 1 (boundaryIdealOrderIso K U hU I) (arithmeticLimitEquiv K U hU x) =
      arithmeticEquiv K I.val I.property.1
        (Additive.ofMul ((M).projection (OrderDual.toDual I) x.toMul)) := by
  rw [arithmeticLimitEquiv, ContinuousAddEquiv.trans_apply, integerReindexEquiv_symm_apply]
  rfl

theorem projection_arithmeticLimitEquiv_symm (I : BI) (x : classGroup U 1) :
    (M).projection (OrderDual.toDual I) ((arithmeticLimitEquiv K U hU).symm x).toMul =
      ((arithmeticEquiv K I.val I.property.1).symm
        (projection U 1 (boundaryIdealOrderIso K U hU I) x)).toMul := by
  have he := projection_arithmeticLimitEquiv K U hU I ((arithmeticLimitEquiv K U hU).symm x)
  rw [ContinuousAddEquiv.apply_symm_apply] at he
  exact congrArg Additive.toMul ((arithmeticEquiv K I.val I.property.1).eq_symm_apply.mpr he.symm)

end HigherDimensionalClassFieldTheory.KatoSaito
