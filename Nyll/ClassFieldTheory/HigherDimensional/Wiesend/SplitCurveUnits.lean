/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveUnits
public import Nyll.SchemeTheory.Morphisms.SplitBoundary

/-! # Exponents of boundary units when all missing points are rational -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral Scheme.Hom.isDominant_of_isOpenImmersion
attribute [local instance] isDominant_fromSpecStalk_genericPoint

variable {k E : Type u} [Field k] [Finite k] [Field E] [Finite E]
    {X C : Scheme.{u}} [IsIntegral C] (d : C ⟶ Spec (.of k))
    [IsProper d] [SmoothOfRelativeDimension 1 d] (j : X ⟶ C)
    [IsOpenImmersion j] [IsCurve k (j ≫ d)] [SmoothOfRelativeDimension 1 (j ≫ d)]

omit [SmoothOfRelativeDimension 1 (j ≫ d)] in
private theorem boundary_card (x : closedPoints C) :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ d)).toAlgebra
    Nat.card k ^ (openSourcePlaceEquiv d j x).deg = Nat.card (C.residueField x.val) := by
  intro base
  let p := X.fromSpecStalk (genericPoint X)
  let hp := fromSpecStalk_genericPoint_comp_base (j ≫ d)
  let v := openSourcePlaceEquiv d j x
  let e : C.residueField x.val ≃+* v.ResidueField :=
    IsLocalRing.ResidueField.mapEquiv (closedPointSourceStalkValuationEquiv d (p ≫ j)
      ((Category.assoc p j d).trans hp) x)
  have := d.finite_residueField_of_closed x
  have : Finite v.ResidueField := Finite.of_equiv _ e.toEquiv
  have : Module.Finite k v.ResidueField := Module.Finite.of_finite
  have h : Nat.card v.ResidueField = Nat.card k ^ v.deg := Module.natCard_eq_pow_finrank
  exact h.symm.trans (Nat.card_congr e.symm.toEquiv)

omit [IsIntegral C] in
private theorem rational_card (q : C ⟶ Spec (.of E)) (a : Spec (.of E) ⟶ C)
    (x : ↥(Spec (.of E))) : Nat.card (C.residueField (a x)) = Nat.card E := by
  have h (y : ↥(Spec (.of E))) := (Scheme.Spec.residueFieldIsoOfField y).commRingCatIsoToRingEquiv
  have : Finite ((Spec (.of E)).residueField x) := Finite.of_equiv E (h x).symm.toEquiv
  have := Finite.of_injective _ (a.residueFieldMap x).hom.injective
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (a.residueFieldMap x).hom.injective).trans_eq
      (Nat.card_congr (h x).toEquiv)
  · exact (Nat.card_congr (h (q (a x))).symm.toEquiv).trans_le
      (Nat.card_le_card_of_injective _ (q.residueFieldMap (a x)).hom.injective)

/-- Multiplication by the order of the multiplicative group of the fibre
field sends all ordinary units into principal units for a split boundary. -/
theorem nsmul_curveUnits_of_split (q : C ⟶ Spec (.of E)) (h : HasSplitBoundary q j)
    {a : CurveClasses (j ≫ d)} (ha : a ∈ curveUnits (j ≫ d)) :
    (Nat.card E - 1) • a ∈ curveWild (j ≫ d) := by
  let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ d)).toAlgebra
  let _ := curveFunctionField (j ≫ d)
  have := essFiniteType_functionField (j ≫ d)
  obtain ⟨_, _, _⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k X.functionField)
  refine pow_mem_boundaryUnits (closedPointPlace (j ≫ d)) (reducedBoundary (j ≫ d))
    (reducedBoundary_spec (j ≫ d)).1 (Nat.card E - 1) ?_ (a := a.toMul) ha
  intro w hw
  obtain ⟨x, rfl⟩ := (openSourcePlaceEquiv d j).surjective w
  rw [ne_eq, reducedBoundary_eq d j, openSourceBoundaryModulus_eq_zero_iff, not_not] at hw
  have hx : x.val ∉ Set.range j := (openSourcePlaceEquiv_mem_boundary_iff d j x).mp hw
  obtain ⟨s, _, y, hy⟩ := h.section hx
  have hc : Nat.card k ^ (openSourcePlaceEquiv d j x).deg = Nat.card (C.residueField x.val) :=
    boundary_card d j x
  rw [hc, ← hy, rational_card q s]

end HigherDimensionalClassFieldTheory.Wiesend
