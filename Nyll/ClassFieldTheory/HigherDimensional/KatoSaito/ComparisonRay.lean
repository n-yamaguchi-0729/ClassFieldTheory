/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ArithmeticEquiv
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ComparisonReindex
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitReduction

/-! # Relative Nisnevich cohomology and the ordinary ray class group -/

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

/-- The cohomological group at a nonzero integral ideal is the classical
ray class group with no archimedean condition. -/
def rayCohomologyEquiv (I : Ideal (𝓞 K)) (hi : I ≠ ⊥) :
    Additive (RayClassGroup (rayModulus K I)) ≃+ Classes (specIdealSheafOrderIso (𝓞 K) I) 1 :=
  (modulusRayEquiv K I).symm.toAdditive.trans (arithmeticEquiv K I hi)

theorem rayCohomologyEquiv_idele (I : Ideal (𝓞 K)) (hi : I ≠ ⊥)
    (a : IdeleGroup K) :
    rayCohomologyEquiv K I hi (Additive.ofMul (QuotientGroup.mk (IdeleGroup.toStandardClass K a))) =
      arithmeticEquiv K I hi (Additive.ofMul (toModulusClasses K I a)) := by
  exact congrArg (fun x => arithmeticEquiv K I hi (Additive.ofMul x))
    (modulusRayEquiv_symm_mk K I a)

include hU in
theorem finite_integer_classes (I : Modulus U) : Finite (Classes I.val 1) := by
  obtain ⟨i, rfl⟩ := (boundaryIdealOrderIso K U hU).surjective I
  exact Finite.of_surjective _ (arithmeticEquiv K i.val i.property.1).surjective

include hU in
theorem compact_integer_classGroup : CompactSpace (classGroup U 1) :=
  compact_classGroup U 1 (finite_integer_classes K U hU)

/-- At one ideal, project the entire divisor system and apply the
connecting homomorphism from the divisor sheaf. -/
def arithmeticStage (i : (BI)ᵒᵈ) : D →ₜ+ (S).X i :=
  let a := arithmeticEquiv K (OrderDual.ofDual i).val (OrderDual.ofDual i).property.1
  let g := (projectionHom (M) i).toAdditive
  have ha : Continuous a := continuous_of_discreteTopology
  ⟨a.toAddMonoidHom.comp g, ha.comp ((M).continuous_projection i)⟩

theorem arithmeticStage_surjective (i : (BI)ᵒᵈ) :
    Function.Surjective (arithmeticStage K U hU i) := by
  let I := OrderDual.ofDual i
  intro y
  obtain ⟨a, rfl⟩ := (arithmeticEquiv K I.val I.property.1).surjective y
  obtain ⟨b, hb⟩ := (isQuotientMap_modulusReduction K P I.val I.property.1 I.property.2).surjective
    a.toMul
  refine ⟨Additive.ofMul (modulusLimitReduction K P b), ?_⟩
  exact congrArg (arithmeticEquiv K I.val I.property.1)
    (congrArg Additive.ofMul hb)

end HigherDimensionalClassFieldTheory.KatoSaito
