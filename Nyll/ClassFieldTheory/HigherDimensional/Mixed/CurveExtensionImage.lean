/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveExtensionGeneric
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDivisorDepth
import StacksFrontier.AlgebraicGeometry.Limits.ClosedImmersionModel
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension

/-! # A finite map birational to the closure of the generic image

Surjectivity on the local ring at the generic point suffices for
birationality to the image, since the image is integral. -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction

open KatoSaito Scheme.Nisnevich

variable {X T : Scheme.{u}} {U : X.Opens}
    {p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ))}

open Stacks.Chow Order Scheme.Nisnevich.MilnorSupport

attribute [local instance] isIntegral_integralComponentAt

variable [IsIntegral T] (i : T ⟶ X) [IsFinite i]

local notation "z" => i (genericPoint T)

theorem integralComponentAt_generic_image :
    integralComponentAt (z) = i.ker := by
  have h : IsIntegral i.image := isIntegral_image_of_isIntegral i
  have he : i (genericPoint T) = genericPointOf i.ker h := by
    calc
      _ = (i.toImage ≫ i.imageι) (genericPoint T) := by rw [i.toImage_imageι]
      _ = _ := by rw [Scheme.Hom.comp_apply, genericPoint_eq_of_isDominant]; rfl
  rw [he, integralComponentAt_genericPointOf]

theorem isBirational_toImage_of_surjective_generic
    (hs : Function.Surjective (i.stalkMap (genericPoint T))) :
    IsBirational i.toImage := by
  have : IsIntegral i.image := isIntegral_image_of_isIntegral i
  have he := genericPoint_eq_of_isDominant i.toImage
  simp only [isBirational_iff, genericPoints_eq_singleton, Set.bijOn_singleton,
    Set.mem_singleton_iff, forall_eq]
  refine ⟨he, (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩⟩
  · have hf : IsField (i.image.presheaf.stalk (i.toImage (genericPoint T))) := by
      rw [he]
      exact Field.toIsField i.image.functionField
    let := hf.toField
    exact (i.toImage.stalkMap _).hom.injective
  · have hs' : Function.Surjective ((i.toImage ≫ i.imageι).stalkMap (genericPoint T)) := by
      rwa [i.toImage_imageι]
    rw [Scheme.Hom.stalkMap_comp] at hs'
    exact Function.Surjective.of_comp hs'

theorem exists_component_of_surjective_generic
    (hs : Function.Surjective (i.stalkMap (genericPoint T))) :
    ∃ g : T ⟶ (integralComponentAt (z)).subscheme, IsFinite g ∧ IsBirational g ∧
      g ≫ (integralComponentAt (z)).subschemeι = i := by
  rw [integralComponentAt_generic_image]
  have : IsFinite (i.toImage ≫ i.imageι) := by rw [i.toImage_imageι]; infer_instance
  exact ⟨i.toImage, IsFinite.of_comp i.toImage i.imageι,
    isBirational_toImage_of_surjective_generic i hs, i.toImage_imageι⟩

theorem height_generic_image_eq :
    height (z) = height (genericPoint T) := by
  apply WithBot.coe_injective
  rw [← height_genericPoint_integralComponent, ← topologicalKrullDim_eq_height_generic,
    ← topologicalKrullDim_eq_height_generic, integralComponentAt_generic_image]
  have : IsIntegral i.image := isIntegral_image_of_isIntegral i
  have : IsFinite (i.toImage ≫ i.imageι) := by rw [i.toImage_imageι]; infer_instance
  have := IsFinite.of_comp i.toImage i.imageι
  have : Surjective i.toImage :=
    surjective_of_isDominant_of_isClosed_range _ i.toImage.isClosedMap.isClosed_range
  exact (topologicalKrullDim_eq_of_isIntegralHom_of_surjective i.toImage).symm

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction
