/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveExtensionFinite
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

/-! # The generic point of an extended normalization

The extended curve induces a surjection of local rings at the
generic point. This is checked before completion where the map
is the normalization followed by a locally closed immersion. -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction

open KatoSaito Scheme.Nisnevich

variable {X T : Scheme.{u}} {U : X.Opens}
    {p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ))}

open Stacks.Chow

variable (C : ClosedCurve p) {m : CurveModel C.normalized}
    (r : CurveRestriction C.inclusion m)

theorem embedding_genericPoint :
    r.embedding (genericPoint C.normalized) = genericPoint r.completion := by
  have : IsDominant r.embedding :=
    ⟨r.embedding.opensRange.isOpen.dense (Set.range_nonempty r.embedding)⟩
  exact genericPoint_eq_of_isDominant r.embedding

theorem extension_genericPoint :
    r.extension (genericPoint r.completion) =
      U.ι (genericPointOf C.ideal inferInstance) := by
  rw [← embedding_genericPoint C r, ← Scheme.Hom.comp_apply, r.embedding_extension]
  have := C.isBirational_normalize.isDominant
  change U.ι (C.ideal.subschemeι (C.normalize (genericPoint C.normalized))) = _
  rw [genericPoint_eq_of_isDominant]
  rfl

theorem extension_genericPoint_mem :
    r.extension (genericPoint r.completion) ∈ U := by
  rw [extension_genericPoint C r]
  exact (genericPointOf C.ideal inferInstance).property

theorem extension_stalkMap_surjective :
    Function.Surjective (r.extension.stalkMap (genericPoint r.completion)) := by
  let z := genericPoint C.normalized
  have h : Function.Surjective ((r.embedding ≫ r.extension).stalkMap z) := by
    rw [r.embedding_extension, ClosedCurve.inclusion, Scheme.Hom.stalkMap_comp,
      Scheme.Hom.stalkMap_comp]
    have := C.isBirational_normalize.isIso_stalkMap z (genericPoint_mem_genericPoints _)
    exact ((ConcreteCategory.bijective_of_isIso (C.normalize.stalkMap z)).surjective.comp
      (C.ideal.subschemeι.stalkMap_surjective _)).comp
        (ConcreteCategory.bijective_of_isIso (U.ι.stalkMap _)).surjective
  rw [Scheme.Hom.stalkMap_comp] at h
  rw [← embedding_genericPoint C r]
  intro b
  obtain ⟨a, ha⟩ := h (r.embedding.stalkMap z b)
  exact ⟨a, (ConcreteCategory.bijective_of_isIso (r.embedding.stalkMap z)).injective ha⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction
