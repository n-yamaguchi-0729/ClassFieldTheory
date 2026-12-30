/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteOverDenseOpen
public import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Limits.ClosedImmersionModel

/-! # Dimension of the image of a quasi-finite morphism over a field -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral Y]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (f : Y ⟶ X)
    [LocallyOfFiniteType f] [LocallyQuasiFinite f] [QuasiCompact f]

include p in
/-- Shrinking the target to the locus of finiteness preserves dimension
on both sides. The morphism may fail to be finite globally. -/
theorem topologicalKrullDim_eq_of_dominant_quasiFinite [IsIntegral X] [IsDominant f] :
    topologicalKrullDim X = topologicalKrullDim Y := by
  obtain ⟨U, hU, hf⟩ := exists_dense_open_isFinite_of_quasiFinite f
  have : IsDominant (f ∣_ U) := IsZariskiLocalAtTarget.restrict ‹IsDominant f› U
  have : Surjective (f ∣_ U) :=
    surjective_of_isDominant_of_isClosed_range _ (f ∣_ U).isClosedMap.isClosed_range
  have hu := hU.nonempty
  have : Nonempty U.toScheme := hu.to_subtype
  have hv : ((f ⁻¹ᵁ U : Y.Opens) : Set Y).Nonempty := by
    obtain ⟨y, _⟩ := (f ∣_ U).surjective (Classical.arbitrary U.toScheme)
    exact ⟨y.val, y.property⟩
  rw [topologicalKrullDim_eq_of_isOpen k X p U U.isOpen hu,
    topologicalKrullDim_eq_of_isOpen k Y (f ≫ p) _ (f ⁻¹ᵁ U).isOpen hv]
  exact (topologicalKrullDim_eq_of_isIntegralHom_of_surjective (f ∣_ U)).symm

include p in
theorem topologicalKrullDim_image_quasiFinite :
    topologicalKrullDim f.image = topologicalKrullDim Y := by
  have : IsIntegral f.image := isIntegral_image_of_isIntegral f
  have : QuasiCompact (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have : QuasiCompact f.toImage := QuasiCompact.of_comp f.toImage f.imageι
  have : LocallyOfFiniteType (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have : LocallyOfFiniteType f.toImage := locallyOfFiniteType_of_comp f.toImage f.imageι
  have : LocallyQuasiFinite (f.toImage ≫ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have : LocallyQuasiFinite f.toImage := LocallyQuasiFinite.of_comp f.toImage f.imageι
  exact topologicalKrullDim_eq_of_dominant_quasiFinite (f.imageι ≫ p) f.toImage

end AlgebraicGeometry
