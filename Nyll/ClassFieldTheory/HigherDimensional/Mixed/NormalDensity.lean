/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalFrobenius
public import Nyll.EtaleFundamentalGroups.CoveringData.PointRule
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective

/-! # Dense Frobenius tests on normal arithmetic schemes, including vertical ones -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

variable {X : Scheme.{u}} [IsIntegral X] [IsNormal X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)

include p in
/-- Frobenius elements from finite extensions of closed residue fields
are dense, regardless of the characteristic of the function field. -/
theorem dense_fieldFrobeniusElements_normal : Dense (fieldFrobeniusElements z) := by
  by_cases hc : IsClosed ({p (genericPoint X)} : Set (Spec (.of (ULift.{u} ℤ))))
  · obtain ⟨k, _, _, c, he⟩ := p.exists_vertical_structure hc
    let b := specULiftZIsTerminal.from (Spec (.of k))
    have : LocallyOfFiniteType (c ≫ b) := by rw [show c ≫ b = p from he]; infer_instance
    have := locallyOfFiniteType_of_comp c b
    obtain ⟨U, hu, hx, h⟩ := exists_isAffineOpen_mem_and_subset
      (c.genericPoint_mem_smoothLocus_of_perfectField (K := k))
    have : Nonempty U.toScheme := ⟨⟨_, hx⟩⟩
    have := isIntegral_of_isOpenImmersion U.ι
    have := p.arithmetic_locallyNoetherian
    have := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
    have : Smooth (U.ι ≫ c) := by
      rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
      exact top_unique fun x _ => h x.property
    let y := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
    exact dense_fieldFrobeniusElements_of_surjective U.ι y
      (fundamentalGroupHom_surjective_of_isOpenImmersion U.ι y)
      (dense_fieldFrobeniusElements_smooth (U.ι ≫ c) y) z
  have := dominant_of_nonclosed_integer_image p _ hc
  exact dense_fieldFrobeniusElements p z

include p in
/-- The same density holds when all points are required to lie in
an arbitrary given nonempty open. -/
theorem dense_frobenius_on_open (U : X.Opens) (hu : genericPoint X ∈ U) :
    Dense {g : π₁ᵉᵗ(z) | ∃ (F : Type u) (_ : Field F) (_ : Finite F)
      (x : Spec (.of F) ⟶ X), Set.range x ⊆ U ∧ IsFieldFrobenius z x g} := by
  have : Nonempty U.toScheme := ⟨⟨_, hu⟩⟩
  have := isIntegral_of_isOpenImmersion U.ι
  have := p.arithmetic_noetherian
  have := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
  have := IsNormalIntegral.of_isOpenImmersion U.ι
  have := IsNormalIntegral.isNormal U.toScheme
  let y := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  let s := (nonempty_fiber_iso (y ≫ U.ι) z).some
  have hs := fundamentalGroupHom_surjective_of_isOpenImmersion U.ι y
  have h := (s.conjAut.surjective.comp hs).denseRange.dense_image
    ((continuous_conjAut s).comp (fundamentalGroupHom U.ι y).continuous)
    (dense_fieldFrobeniusElements_normal (U.ι ≫ p) y)
  apply h.mono
  rintro _ ⟨a, ⟨F, _, _, x, ha⟩, rfl⟩
  refine ⟨F, inferInstance, inferInstance, x ≫ U.ι, ?_, (ha.map U.ι).conjAut z s⟩
  rintro _ ⟨w, rfl⟩
  exact (x w).property

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
