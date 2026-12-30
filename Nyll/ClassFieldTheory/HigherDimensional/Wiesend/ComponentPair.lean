/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ComponentImage
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.ArithmeticFiber

/-! # The arithmetic pair on the separated class group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}}

variable [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] (z : Spec (.of Ω) ⟶ X)

local notation "ρ" => reciprocity p z
local notation "D" => AddSubgroup.connectedComponentOfZero (Classes p)

/-- The reciprocity image together with its discrete integer degree, in the same
arithmetic fibre product as for Chow groups. -/
def reciprocityPair : Classes p →+ Additive (arithmeticFiber p z) where
  toFun a := Additive.ofMul ⟨((ρ a).toMul, Multiplicative.ofAdd (degree p a)),
    (profiniteDegree_eq_intCast p z _ _).mp (profiniteDegree_reciprocity p z a)⟩
  map_zero' := Additive.toMul.injective (Subtype.ext (Prod.ext
    (congrArg Additive.toMul (map_zero ρ)) (congrArg Multiplicative.ofAdd (map_zero (degree p)))))
  map_add' a b := Additive.toMul.injective (Subtype.ext (Prod.ext
    (congrArg Additive.toMul (map_add ρ a b))
    (congrArg Multiplicative.ofAdd (map_add (degree p) a b))))

theorem continuous_reciprocityPair : Continuous (reciprocityPair p z) :=
  continuous_ofMul.comp (((continuous_toMul.comp (continuous_reciprocity p z)).prodMk
    (continuous_ofAdd.comp (continuous_degree p))).subtype_mk _)

namespace ComponentSequence

variable {p z} (h : ComponentSequence p z)

include h in
theorem reciprocityPair_ker : (reciprocityPair p z).ker = D := by
  rw [← h.kernel]
  refine AddSubgroup.ext fun a => ?_
  constructor
  · intro ha
    exact congrArg (fun b : Additive (arithmeticFiber p z) => Additive.ofMul b.toMul.val.1)
      (AddMonoidHom.mem_ker.mp ha)
  · intro ha
    exact Additive.toMul.injective (Subtype.ext (Prod.ext
      (congrArg Additive.toMul (AddMonoidHom.mem_ker.mp ha))
      (congrArg Multiplicative.ofAdd
        (AddMonoidHom.mem_ker.mp (reciprocity_ker_le_degree_ker p z ha)))))

include h in
theorem reciprocityPair_surjective : Function.Surjective (reciprocityPair p z) := by
  intro g
  obtain ⟨a, hd, he⟩ := (h.exists_reciprocity_iff g.toMul.val.1 g.toMul.val.2.toAdd).mpr
    g.toMul.property
  exact ⟨a, Additive.toMul.injective (Subtype.ext (Prod.ext he
    (congrArg Multiplicative.ofAdd hd)))⟩

/-- The algebraic part of the identification with the arithmetic fibre product. -/
def pairEquiv : SeparatedClasses p ≃+ Additive (arithmeticFiber p z) :=
  (QuotientAddGroup.quotientAddEquivOfEq h.reciprocityPair_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ h.reciprocityPair_surjective)

@[simp]
theorem pairEquiv_mk (a : Classes p) :
    h.pairEquiv (QuotientAddGroup.mk a) = reciprocityPair p z a := rfl

theorem continuous_pairEquiv : Continuous h.pairEquiv :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_reciprocityPair p z)

/-- Regard a separated degree-zero class as a separated class. -/
def includeDegreeZero : DegreeZeroClasses p →+ SeparatedClasses p :=
  QuotientAddGroup.map _ _ (degree p).ker.subtype h.component.ge

@[simp]
theorem includeDegreeZero_mk (a : (degree p).ker) :
    h.includeDegreeZero (QuotientAddGroup.mk a) = QuotientAddGroup.mk a.val := rfl

theorem continuous_includeDegreeZero : Continuous h.includeDegreeZero :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    (QuotientAddGroup.continuous_mk.comp continuous_subtypeVal)

theorem pairEquiv_includeDegreeZero (x : DegreeZeroClasses p) :
    (h.pairEquiv (h.includeDegreeZero x)).toMul.val = ((h.degreeZeroEquiv x).val.toMul, 1) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change (h.pairEquiv (h.includeDegreeZero (QuotientAddGroup.mk a))).toMul.val =
    ((h.degreeZeroEquiv (QuotientAddGroup.mk a)).val.toMul, 1)
  rw [h.includeDegreeZero_mk, h.pairEquiv_mk, h.degreeZeroEquiv_mk]
  exact Prod.ext rfl (congrArg Multiplicative.ofAdd (AddMonoidHom.mem_ker.mp a.property))

end ComponentSequence

end HigherDimensionalClassFieldTheory.Wiesend
