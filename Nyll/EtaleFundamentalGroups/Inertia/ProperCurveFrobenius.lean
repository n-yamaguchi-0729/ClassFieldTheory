/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.ProperCurveUnramified
public import Nyll.EtaleFundamentalGroups.Frobenius.Spectrum
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointArtinFrobenius

/-! # Unramified Frobenius at the closed points of a proper curve -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve LocalClassFieldTheory FunctionField.RayClass

namespace EtaleFundamentalGroups.Inertia

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

local notation "F" => X.functionField
local notation "Ω" => SeparableClosure F
local notation "η" => X.genericExtensionMorphism Ω

/-- The valuation-ring residue point computes precisely the class of the
scheme closed point, since the residue fields are isomorphic. -/
theorem closedPointPlaceResiduePoint_frobenius (x : closedPoints X) :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    let v : Place k F := closedPointPlace c x
    let := c.finite_residueField_of_closed x
    ∀ [Finite v.ResidueField],
      fieldPointFrobenius η (E := v.ResidueField) (closedPointPlaceResiduePoint c x) =
        closedPointFrobenius η x := by
  intro base v finX finV
  rw [closedPointPlaceResiduePoint_eq_fromSpecResidueField]
  let e := IsLocalRing.ResidueField.mapEquiv (closedPointStalkValuationEquiv c x)
  exact closedPointFrobenius_of_card η x (k := v.ResidueField) _ (Nat.card_congr e.toEquiv)

private theorem withResidueClosure (E : Type u) [Field E] {P : Prop}
    (h : ∀ (κ : Type u) [Field κ] [Algebra E κ] [IsSepClosure E κ] [IsSepClosed κ], P) :
    P :=
  h (SeparableClosure E)

/-- The unramified generic equivalence identifies the arithmetic Frobenius
of each place with the Frobenius of its centre. -/
theorem unramifiedEquivAbelian_frobenius (x : closedPoints X) :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    ∀ [Algebra (RatFunc k) F]
      [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    let := c.finite_residueField_of_closed x
    unramifiedEquivAbelian c (arithmeticRayFrobenius 0 (closedPointPlace c x) rfl) =
      closedPointFrobenius η x := by
  intro base alg tower curve principal finX
  let v : Place k F := closedPointPlace c x
  have : Finite v.ResidueField := FunctionField.finite_residueField k F v
  let := Fintype.ofFinite v.ResidueField
  apply withResidueClosure v.ResidueField
  intro κ fieldκ algκ sepκ closedκ
  obtain ⟨Q, hmax⟩ := Ideal.exists_maximal (integralClosure v.toValuationSubring Ω)
  obtain ⟨t, d, hd, hray⟩ :=
    @exists_closedPoint_frobenius_decomposition_ray k _ _ X _ c _ x alg tower curve principal
      0 rfl κ fieldκ algκ sepκ closedκ Q hmax
  rw [← hray, unramifiedEquivAbelian_mk,
    ← closedPointPlaceResiduePoint_frobenius c x, fieldPointFrobenius_eq _ _ κ t, hd]
  rfl

end EtaleFundamentalGroups.Inertia
