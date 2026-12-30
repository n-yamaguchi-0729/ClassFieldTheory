/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayZero
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricCases

/-! # The degree-zero ray limit and the arithmetic projection kernel -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicCurve Topology
open EtaleFundamentalGroups.Inertia FunctionField.RayClass

open ProCGroups.InverseSystems AlgebraicGeometry.FiniteEtale ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral curveRayAddCommGroup
  discreteTopology_curveRayClasses instAddCommGroupAddInverseLimit

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "F" => X.functionField
local notation "v" => closedPointPlace c

local notation "D" => curveRayModulus c
local notation "hD" => curveRayModulus_interior c

theorem degree_curveEquiv_symm (a : CurveClasses c) :
    degree c ((curveEquiv c).symm a) = curveDegree c a := by
  rw [← curveEquiv_degree, ContinuousAddEquiv.apply_symm_apply]

/-- The degree-zero groups in the intrinsic and Wiesend presentations
are isomorphic via the comparison on the full curve classes. -/
def curveDegreeZeroEquiv : (curveDegree c).ker ≃ₜ+ (degree c).ker where
  toFun a := ⟨(curveEquiv c).symm a.val, (degree_curveEquiv_symm c a.val).trans a.property⟩
  invFun a := ⟨curveEquiv c a.val, (curveEquiv_degree c a.val).trans a.property⟩
  left_inv a := Subtype.ext ((curveEquiv c).apply_symm_apply a.val)
  right_inv a := Subtype.ext ((curveEquiv c).symm_apply_apply a.val)
  map_add' a b := Subtype.ext (map_add (curveEquiv c).symm a.val b.val)
  continuous_toFun := ((curveEquiv c).symm.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((curveEquiv c).continuous.comp continuous_subtypeVal).subtype_mk _

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)

local notation "Π" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))
local notation "δ" =>
  MonoidHom.toAdditiveLeft (ContinuousMonoidHom.toMonoidHom (profiniteDegree c z))

/-- The restriction of Artin reciprocity to the kernel of degree. -/
def curveArtinZeroEquiv : (curveDegree c).ker ≃ₜ+ (δ).ker :=
  (curveDegreeZeroEquiv c).trans (curve_geometricSequence c z).degreeZero.choose

theorem curveArtinZeroEquiv_val (a : (curveDegree c).ker) :
    (curveArtinZeroEquiv c z a).val = curveArtin c z a.val := by
  refine ((curve_geometricSequence c z).degreeZero.choose_spec (curveDegreeZeroEquiv c a)).trans ?_
  change reciprocity c z ((curveEquiv c).symm a.val) = _
  rw [← curveEquiv_reciprocity, ContinuousAddEquiv.apply_symm_apply]

/-- The kernel of the arithmetic projection of the abelian étale
fundamental group is exactly the limit of the finite degree-zero ray groups. -/
def curveGeometricRayEquiv : (δ).ker ≃ₜ+ (curveRayZeroSystem c).inverseLimit :=
  (curveArtinZeroEquiv c z).symm.trans (curveRayZeroLimitEquiv c)

theorem curveGeometricRayEquiv_projection (i : ℕ) (a : (curveDegree c).ker) :
    (curveRayZeroSystem c).projection i (curveGeometricRayEquiv c z (curveArtinZeroEquiv c z a)) =
      curveRayZeroProjection c i a := by
  rw [curveGeometricRayEquiv, ContinuousAddEquiv.trans_apply,
    ContinuousAddEquiv.symm_apply_apply, curveRayZeroLimitEquiv_projection]

theorem curveGeometricRayEquiv_symm_val (a : (curveRayZeroSystem c).inverseLimit) :
    ((curveGeometricRayEquiv c z).symm a).val =
      curveArtin c z ((curveRayZeroLimitEquiv c).symm a).val :=
  curveArtinZeroEquiv_val c z _

end HigherDimensionalClassFieldTheory.Wiesend
