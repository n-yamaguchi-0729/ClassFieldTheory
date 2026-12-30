/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveWiesend
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayArithmetic
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayGeometric

/-! # Reciprocity of the cohomological class group of an open curve -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicCurve
open EtaleFundamentalGroups.Inertia

namespace HigherDimensionalClassFieldTheory.KatoSaito.Curve

open Wiesend ProCGroups.InverseSystems Topology AlgebraicGeometry.FiniteEtale

attribute [local instance] IsVariety.toIsIntegral curveRayAddCommGroup
  discreteTopology_curveRayClasses instAddCommGroupAddInverseLimit

variable {k : Type u} [Field k] {D T : Scheme.{u}} [IsIntegral D] [IsIntegral T]
    (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : T ⟶ D) [IsOpenImmersion j] [IsCurve k (j ≫ d)]
    [SmoothOfRelativeDimension 1 (j ≫ d)]

variable [Finite k]

local notation "V" => j.opensRange
local notation "c" => j ≫ d
local notation "m" I:max => curvePlaceModulus d j I
local notation "hm" I:max => curvePlaceModulus_interior d j I
local notation "B" => boundaryPower V
local notation "S" => powerSystem V 1

open ClassFormation

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ T)

local notation "Π" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))
local notation "δ" =>
  MonoidHom.toAdditiveLeft (ContinuousMonoidHom.toMonoidHom (profiniteDegree c z))

/-- The map from the relative cohomology limit to the arithmetic fundamental group. -/
def reciprocity : classGroup V 1 →ₜ+ Π where
  toAddMonoidHom := (curveArtin c z).comp (classGroupEquiv d j).symm.toAddMonoidHom
  continuous_toFun := (continuous_curveArtin c z).comp (classGroupEquiv d j).symm.continuous

theorem reciprocity_classGroupEquiv (a : CurveClasses c) :
    reciprocity d j z (classGroupEquiv d j a) = curveArtin c z a :=
  congrArg (curveArtin c z) ((classGroupEquiv d j).symm_apply_apply a)

theorem reciprocity_wiesendEquiv (a : Wiesend.Classes c) :
    reciprocity d j z (wiesendEquiv d j a) = Wiesend.reciprocity c z a :=
  (reciprocity_classGroupEquiv d j z _).trans (curveEquiv_reciprocity c z a)

theorem reciprocity_cycle (a : ZeroCycle T) :
    reciprocity d j z (cycle d j a) = artin c z a :=
  (reciprocity_classGroupEquiv d j z _).trans (curveArtin_curveCycles c z a)

theorem reciprocity_point (x : closedPoints T) :
    let := (c).finite_residueField_of_closed x
    reciprocity d j z (cycle d j (ZeroCycle.point x)) = Additive.ofMul (closedPointFrobenius z x) :=
  (reciprocity_cycle d j z _).trans (artin_point c z x)

theorem reciprocity_injective : Function.Injective (reciprocity d j z) :=
  (injective_curveArtin c z).comp (classGroupEquiv d j).symm.injective

theorem dense_reciprocity : DenseRange (reciprocity d j z) :=
  (dense_curveArtin c z).comp (classGroupEquiv d j).symm.surjective.denseRange
    (continuous_curveArtin c z)

theorem profiniteDegree_reciprocity (b : classGroup V 1) :
    (δ) (reciprocity d j z b) = (degree d j b : ZHat) :=
  profiniteDegree_curveArtin c z ((classGroupEquiv d j).symm b)

/-- The only obstruction to an inverse is the profinite degree modulo the integers. -/
theorem reciprocity_exact : Function.Exact (reciprocity d j z) (degreeObstruction c z) := by
  intro b
  rw [(curve_geometricSequence c z).exact]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, reciprocity_wiesendEquiv d j z a⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := (wiesendEquiv d j).surjective a
    exact ⟨x, (reciprocity_wiesendEquiv d j z x).symm⟩

/-- Lift degree-zero classes in both directions. -/
def degreeZeroEquiv : (degree d j).toAddMonoidHom.ker ≃ₜ+ (curveDegree c).ker where
  toFun a := ⟨(classGroupEquiv d j).symm a.val, a.property⟩
  invFun a := ⟨classGroupEquiv d j a.val, (degree_classGroupEquiv d j a.val).trans a.property⟩
  left_inv a := Subtype.ext ((classGroupEquiv d j).apply_symm_apply a.val)
  right_inv a := Subtype.ext ((classGroupEquiv d j).symm_apply_apply a.val)
  map_add' a b := Subtype.ext (map_add (classGroupEquiv d j).symm a.val b.val)
  continuous_toFun :=
    ((classGroupEquiv d j).symm.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((classGroupEquiv d j).continuous.comp continuous_subtypeVal).subtype_mk _

/-- Reciprocity is a topological isomorphism on the degree-zero subgroups. -/
def geometricEquiv : (degree d j).toAddMonoidHom.ker ≃ₜ+ (δ).ker :=
  (degreeZeroEquiv d j).trans (curveArtinZeroEquiv c z)

theorem geometricEquiv_val (a : (degree d j).toAddMonoidHom.ker) :
    (geometricEquiv d j z a).val = reciprocity d j z a.val :=
  curveArtinZeroEquiv_val c z (degreeZeroEquiv d j a)

theorem geometricEquiv_symm_val (b : (δ).ker) :
    reciprocity d j z ((geometricEquiv d j z).symm b).val = b.val := by
  rw [← geometricEquiv_val, ContinuousAddEquiv.apply_symm_apply]

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
