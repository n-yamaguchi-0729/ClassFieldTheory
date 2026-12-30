/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayLimit

/-! # The compact degree-zero subgroup as a limit of finite ray groups -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicCurve Topology
open EtaleFundamentalGroups.Inertia FunctionField.RayClass

open ProCGroups.InverseSystems

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral curveRayAddCommGroup
  discreteTopology_curveRayClasses instAddCommGroupAddInverseLimit

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "F" => X.functionField
local notation "v" => closedPointPlace c

local notation "D" => curveRayModulus c
local notation "hD" => curveRayModulus_interior c

/-- Reduction between two levels on the degree-zero subgroups. -/
def curveRayZeroTransition {i j : ℕ} (h : i ≤ j) :
    (curveRayDegree c (D j)).ker →+ (curveRayDegree c (D i)).ker :=
  ((curveRayTransition c (curveRayModulus_mono c h)).comp
    (curveRayDegree c (D j)).ker.subtype).codRestrict _
    fun a => (curveRayDegree_transition c (curveRayModulus_mono c h) a.val).trans a.property

/-- The tower of finite degree-zero subgroups with their reduction maps. -/
def curveRayZeroSystem : InverseSystem (I := ℕ) where
  X i := (curveRayDegree c (D i)).ker
  topologicalSpace _ := inferInstance
  map hij := curveRayZeroTransition c hij
  continuous_map _ := continuous_of_discreteTopology
  map_id _ := funext fun a => Subtype.ext (curveRayTransition_refl c a.val)
  map_comp hij hjk := funext fun a => Subtype.ext (curveRayTransition_comp c
    (curveRayModulus_mono c hij) (curveRayModulus_mono c hjk) a.val)

instance (i : ℕ) : AddCommGroup ((curveRayZeroSystem c).X i) :=
  inferInstanceAs (AddCommGroup (curveRayDegree c (D i)).ker)

instance (i : ℕ) : DiscreteTopology ((curveRayZeroSystem c).X i) :=
  inferInstanceAs (DiscreteTopology (curveRayDegree c (D i)).ker)

instance (i : ℕ) : Finite ((curveRayZeroSystem c).X i) := finite_curveRayDegree_ker c (D i)

instance : IsAddGroupSystem (curveRayZeroSystem c) where
  map_zero hij := map_zero (curveRayZeroTransition c hij)
  map_add hij := map_add (curveRayZeroTransition c hij)
  map_neg hij := map_neg (curveRayZeroTransition c hij)

/-- The degree-zero projection is computed by the same ray representative. -/
def curveRayZeroProjection (i : ℕ) :
    (curveDegree c).ker →ₜ+ (curveRayZeroSystem c).X i where
  toAddMonoidHom := ((curveRayMap c (D i) (hD i)).comp (curveDegree c).ker.subtype).codRestrict
    (curveRayDegree c (D i)).ker fun a => (curveRayDegree_map c _ _ a.val).trans a.property
  continuous_toFun := ((isQuotientMap_curveRayMap c (D i) (hD i)).continuous.comp
    continuous_subtypeVal).subtype_mk _

theorem surjective_curveRayZeroProjection (i : ℕ) :
    Function.Surjective (curveRayZeroProjection c i) := by
  change Function.Surjective (fun a : (curveDegree c).ker =>
    (curveRayZeroProjection c i a : (curveRayDegree c (D i)).ker))
  intro b
  obtain ⟨a, ha⟩ := (isQuotientMap_curveRayMap c (D i) (hD i)).surjective b.val
  refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
  change curveDegree c a = 0
  rw [← curveRayDegree_map c _ (hD i), ha]
  exact b.property

theorem compatible_curveRayZeroProjection :
    (curveRayZeroSystem c).CompatibleMaps (fun i => curveRayZeroProjection c i) :=
  fun i j hij => funext fun a => Subtype.ext
    (curveRayTransition_map c (curveRayModulus_mono c hij) (hD i) (hD j) a.val)

theorem curveRayZeroProjection_separates (a : (curveDegree c).ker)
    (ha : ∀ i, curveRayZeroProjection c i a = 0) : a = 0 := by
  apply Subtype.ext
  apply (curveRayLimitEquiv c).injective
  apply (curveRaySystem c).ext
  intro i
  rw [curveRayLimitEquiv_projection, curveRayLimitEquiv_projection, AddSubgroup.coe_zero,
    map_zero]
  exact congrArg (fun b : (curveRayDegree c (D i)).ker => b.val) (ha i)

/-- The degree-zero kernel is compact and recovered by the finite
degree-zero ray groups without any arithmetic completion. -/
def curveRayZeroLimitEquiv :
    (curveDegree c).ker ≃ₜ+ (curveRayZeroSystem c).inverseLimit := by
  have : CompactSpace (curveDegree c).ker := isCompact_iff_compactSpace.mp
    (isCompact_curveDegree_ker c)
  exact (curveRayZeroSystem c).addEquivOfSeparating (curveRayZeroProjection c)
    (compatible_curveRayZeroProjection c) (surjective_curveRayZeroProjection c)
    (curveRayZeroProjection_separates c)

theorem curveRayZeroLimitEquiv_projection (i : ℕ) (a : (curveDegree c).ker) :
    (curveRayZeroSystem c).projection i (curveRayZeroLimitEquiv c a) =
      curveRayZeroProjection c i a := rfl

end HigherDimensionalClassFieldTheory.Wiesend
