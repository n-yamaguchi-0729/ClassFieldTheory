/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.Principal
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.PointwiseDivisor

/-! # The integral closed curves defining rational equivalence in dimension zero -/

public section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.ZeroCycle

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k))

/-- An integral separated scheme of finite type over a field and of
delta-dimension one is a curve in the geometric sense. -/
theorem isCurve_of_dimension_one [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (h : schemeDeltaDimension (fieldChowSituation k) p = ((1 : ℤ) : EInt)) : IsCurve k p := by
  rw [schemeDeltaDimension_eq_genericPoint] at h
  have hd : relativeDimension (fieldChowSituation k).dimensionFunction p (genericPoint X) = 1 := by
    exact WithBotTop.coe_injective h
  refine { toIsIntegral := inferInstance
           topologicalKrullDim_eq_one := ?_ }
  rw [topologicalKrullDim_eq_relativeDimension_toNat (fieldChowSituation k) (fun _ _ ↦ rfl)
    p (𝟙 X) (genericPoint X) ((IrreducibleSpace.isIrreducible_univ X).isGenericPoint_genericPoint
      isClosed_univ)]
  rw [show ((𝟙 X) : X ⟶ X) (genericPoint X) = genericPoint X from rfl, hd]
  rfl

omit [IsIntegral X] in
/-- A generator of rational equivalence is the pushforward of a principal
zero-cycle of an integral curve, with its original rational function. -/
theorem ofCycle_principalDivisorPushforward [LocallyOfFiniteType p] [CompactSpace X]
    (V : X.IdealSheafData) [IsCurve k (V.subschemeι ≫ p)]
    (g : (rationalFunctions V.subscheme)ˣ) :
    let := LocallyOfFiniteType.jacobsonSpace p
    ofCycle (principalDivisorPushforward (fieldChowSituation k) p V inferInstance g) =
      push V.subschemeι (principal (V.subschemeι ≫ p)
        ((rationalFunctionsEquivFunctionField V.subscheme).val g.val)) := by
  intro jac
  have := QuasiCompact.compactSpace_of_compactSpace V.subschemeι
  let c := V.subschemeι ≫ p
  let f := (rationalFunctionsEquivFunctionField V.subscheme).val g.val
  exact ofCycle_properPushforward (fieldChowSituation k) (fun _ _ ↦ rfl) c p V.subschemeι rfl
    (principalDivisorCycle (fieldChowSituation k) c (curve_dimension c) f)

end AlgebraicGeometry.ZeroCycle
