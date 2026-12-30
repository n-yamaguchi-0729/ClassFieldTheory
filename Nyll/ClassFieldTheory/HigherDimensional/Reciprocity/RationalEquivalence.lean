/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.ClosedSubscheme
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.Principal

/-! # Reciprocity vanishes on the generators of rational equivalence -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale Stacks.Chow

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X)

/-- The pushforward of a principal divisor from any integral closed curve
maps to zero. This is the relation defining the Stacks Chow group. -/
theorem artin_principalDivisorPushforward (V : X.IdealSheafData) (hV : IsIntegral V.subscheme)
    (h : schemeDeltaDimension (fieldChowSituation k) (V.subschemeι ≫ p) = ((1 : ℤ) : EInt))
    (g : (rationalFunctions V.subscheme)ˣ) :
    let := QuasiCompact.compactSpace_of_compactSpace p
    artin p z (ZeroCycle.ofCycle (principalDivisorPushforward
      (fieldChowSituation k) p V hV g)) = 0 := by
  intro compact
  let c := V.subschemeι ≫ p
  have : IsCurve k c := ZeroCycle.isCurve_of_dimension_one c h
  have := LocallyOfFiniteType.jacobsonSpace p
  let y := V.subscheme.genericExtensionMorphism (SeparableClosure V.subscheme.functionField)
  let e := (rationalFunctionsEquivFunctionField V.subscheme).val
  have hne : e g.val ≠ 0 := (g.isUnit.map e).ne_zero
  apply Additive.toMul.injective
  rw [ZeroCycle.ofCycle_principalDivisorPushforward, ← artin_push c y p z V.subschemeι,
    Curves.artin_principal c y hne, toMul_zero, map_one, toMul_zero]

end HigherDimensionalClassFieldTheory
