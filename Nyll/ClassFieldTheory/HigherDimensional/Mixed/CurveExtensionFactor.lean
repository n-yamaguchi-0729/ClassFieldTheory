/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveExtensionImage

/-! # Factoring a completed curve through its reduced closure

The image point is the original curve's generic point in the open.
The projection from the completion is finite and birational, with
composite equal to the given map to the ambient scheme. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction

open KatoSaito Scheme.Nisnevich

variable {X T : Scheme.{u}} {U : X.Opens}
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsSeparated q] [LocallyOfFiniteType q]
    {p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ))}
    (C : ClosedCurve p) {m : CurveModel C.normalized}
    (r : CurveRestriction C.inclusion m)

open Stacks.Chow Order Scheme.Nisnevich.MilnorSupport

attribute [local instance] isIntegral_integralComponentAt

/-- The point of the ambient scheme corresponding to the closed curve
in the open. Its underlying point is independent of the completion. -/
def curvePoint : PointOne X := by
  have := extension_isFinite q C r
  exact ⟨U.ι (genericPointOf C.ideal inferInstance), by
    rw [← extension_genericPoint C r, height_generic_image_eq, r.completion_height]⟩

theorem curvePoint_val :
    (curvePoint q C r).val = U.ι (genericPointOf C.ideal inferInstance) := rfl

theorem curvePoint_mem : (curvePoint q C r).val ∈ U :=
  (genericPointOf C.ideal inferInstance).property

theorem curvePoint_eq_generic :
    (curvePoint q C r).val = r.extension (genericPoint r.completion) :=
  (extension_genericPoint C r).symm

theorem curvePoint_independent {m' : CurveModel C.normalized}
    (s : CurveRestriction C.inclusion m') : curvePoint q C r = curvePoint q C s :=
  Subtype.ext rfl

local notation "Z" => integralComponentAt (Subtype.val (curvePoint q C r))

theorem exists_curveProjection :
    ∃ g : r.completion ⟶ (Z).subscheme,
      IsFinite g ∧ IsBirational g ∧ g ≫ (Z).subschemeι = r.extension := by
  have := extension_isFinite q C r
  rw [curvePoint_eq_generic]
  exact exists_component_of_surjective_generic r.extension (extension_stalkMap_surjective C r)

/-- Projection of the completed normalization to the closure of the
original curve with its reduced structure. -/
def curveProjection : r.completion ⟶ (Z).subscheme :=
  (exists_curveProjection q C r).choose

instance curveProjection_isFinite : IsFinite (curveProjection q C r) :=
  (exists_curveProjection q C r).choose_spec.1

theorem curveProjection_isBirational : IsBirational (curveProjection q C r) :=
  (exists_curveProjection q C r).choose_spec.2.1

theorem curveProjection_subschemeι :
    curveProjection q C r ≫ (Z).subschemeι = r.extension :=
  (exists_curveProjection q C r).choose_spec.2.2

theorem curveProjection_unique (g : r.completion ⟶ (Z).subscheme)
    (h : g ≫ (Z).subschemeι = r.extension) : g = curveProjection q C r :=
  (cancel_mono (Z).subschemeι).mp (h.trans (curveProjection_subschemeι q C r).symm)

instance curveProjection_surjective : Surjective (curveProjection q C r) := by
  have := (curveProjection_isBirational q C r).isDominant
  exact surjective_of_isDominant_of_isClosed_range _
    (curveProjection q C r).isClosedMap.isClosed_range

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction
