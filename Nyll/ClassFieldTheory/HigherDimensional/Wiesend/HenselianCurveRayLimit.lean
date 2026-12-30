/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayTransition
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayCompletion

/-! # Full curve classes as the inverse limit of all ray levels

The levels retain their entire integral degree groups. They are
discrete, generally infinite, and have compact kernels. -/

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

/-- The tower of classical ray groups with the actual reduction maps. -/
def curveRaySystem : InverseSystem (I := ℕ) where
  X i := CurveRayClasses c (D i)
  topologicalSpace _ := inferInstance
  map hij := curveRayTransition c (curveRayModulus_mono c hij)
  continuous_map _ := continuous_of_discreteTopology
  map_id _ := funext (curveRayTransition_refl c)
  map_comp hij hjk := funext (curveRayTransition_comp c
    (curveRayModulus_mono c hij) (curveRayModulus_mono c hjk))

instance (i : ℕ) : AddCommGroup ((curveRaySystem c).X i) :=
  curveRayAddCommGroup c (D i)

instance (i : ℕ) : DiscreteTopology ((curveRaySystem c).X i) :=
  discreteTopology_curveRayClasses c (D i)

instance : IsAddGroupSystem (curveRaySystem c) where
  map_zero hij := map_zero (curveRayTransition c (curveRayModulus_mono c hij))
  map_add hij := map_add (curveRayTransition c (curveRayModulus_mono c hij))
  map_neg hij := map_neg (curveRayTransition c (curveRayModulus_mono c hij))

/-- The canonical continuous surjection to a ray level. -/
def curveRayProjection (i : ℕ) : CurveClasses c →ₜ+ (curveRaySystem c).X i where
  toAddMonoidHom := curveRayMap c (D i) (hD i)
  continuous_toFun := (isQuotientMap_curveRayMap c (D i) (hD i)).continuous

theorem curveRayProjection_eq_zero (i : ℕ) (a : CurveClasses c) :
    curveRayProjection c i a = 0 ↔ a ∈ curveRayUnits c (D i) := by
  rw [← curveRayMap_ker c (D i) (hD i)]
  rfl

theorem surjective_curveRayProjection (i : ℕ) :
    Function.Surjective (curveRayProjection c i) :=
  (isQuotientMap_curveRayMap c (D i) (hD i)).surjective

theorem compatible_curveRayProjection :
    (curveRaySystem c).CompatibleMaps (fun i => curveRayProjection c i) :=
  fun i j hij => funext (curveRayTransition_map c (curveRayModulus_mono c hij) (hD i) (hD j))

theorem compact_curveRayProjection_ker (i : ℕ) :
    IsCompact ((curveRayProjection c i).toAddMonoidHom.ker : Set (CurveClasses c)) := by
  change IsCompact ((curveRayMap c (D i) (hD i)).ker : Set (CurveClasses c))
  rw [curveRayMap_ker]
  exact isCompact_curveRayUnits c _

theorem cofinal_curveRayProjection :
    ∀ U ∈ 𝓝 (0 : CurveClasses c), ∃ i, ∀ a, curveRayProjection c i a = 0 → a ∈ U := by
  intro U hU
  obtain ⟨i, _, hi⟩ := (hasBasis_curveRayUnits_nsmul c).mem_iff.mp hU
  exact ⟨i, fun a ha => hi ((curveRayProjection_eq_zero c i a).mp ha)⟩

/-- No extra profinite degree classes occur in this inverse limit. -/
def curveRayLimitEquiv : CurveClasses c ≃ₜ+ (curveRaySystem c).inverseLimit := by
  have := totallyDisconnected_curveClasses c
  exact rayLiftEquiv _ (curveRayProjection c) (compatible_curveRayProjection c)
    (surjective_curveRayProjection c) (compact_curveRayProjection_ker c 0)
    (cofinal_curveRayProjection c)

theorem curveRayLimitEquiv_projection (i : ℕ) (a : CurveClasses c) :
    (curveRaySystem c).projection i (curveRayLimitEquiv c a) = curveRayProjection c i a := rfl

/-- The henselian group maps into the same limit by its ray reductions. -/
def henselianCurveRayLift : henselianCurveClasses c →ₜ+ (curveRaySystem c).inverseLimit where
  toAddMonoidHom := (curveRayLimitEquiv c).toAddMonoidHom.comp (henselianCurveClasses c).subtype
  continuous_toFun := (curveRayLimitEquiv c).continuous.comp continuous_subtypeVal

theorem henselianCurveRayLift_projection (i : ℕ) (a : henselianCurveClasses c) :
    (curveRaySystem c).projection i (henselianCurveRayLift c a) =
      henselianCurveRayMap c (D i) (hD i) a := rfl

theorem dense_henselianCurveRayLift : DenseRange (henselianCurveRayLift c) :=
  (curveRayLimitEquiv c).surjective.denseRange.comp
    (dense_henselianCurveClasses c).denseRange_subtypeVal (curveRayLimitEquiv c).continuous

theorem isEmbedding_henselianCurveRayLift : IsEmbedding (henselianCurveRayLift c) :=
  (curveRayLimitEquiv c).toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal

end HigherDimensionalClassFieldTheory.Wiesend
