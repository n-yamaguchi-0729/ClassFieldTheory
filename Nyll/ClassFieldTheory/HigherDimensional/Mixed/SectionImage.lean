/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.OpenImage
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveFamilyKernel
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.SplitCartier
import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.SplitHorizontal
import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.HorizontalKernel
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.RegularSchemes

/-! # Open images of sections in arithmetic curve families -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups.CartierBoundary

variable {S Y A : Scheme.{u}} [IsIntegral S] [IsIntegral Y] [IsIntegral A]
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [QuasiCompact r]
    [IsSeparated r] [IsDominant r] (hS : IsRegular S)
    (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] (hb : HasSplitBoundary f j)
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (b : Spec (.of L) ⟶ S) (z : Spec (.of Ω) ⟶ A)

include hS hb hs r in
omit [QuasiCompact j] [IsSeparated r] in
/-- The image of a section is open in the abelianized fundamental
group even in the presence of horizontal boundary. -/
theorem isOpen_abelian_range_section :
    IsOpen (Set.range (abelianFundamentalGroupHom b s z)) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := (f ≫ r).arithmetic_noetherian
  have hY := isRegular_of_smooth f inferInstance hS
  obtain ⟨D, e, he⟩ := hb.exists_cartier
  have : IsIntegral D.val.supportComplement.toScheme := IsIntegral.of_isIso e.hom
  let u := z ≫ e.hom
  let y := z ≫ j
  have hd : D.IsAmbientRegularAlongSupport :=
    fun x _ ↦ ((isRegular_iff_regular_stalks _).mp hY).2 x
  have hk := finite_abelianKernel_of_horizontal (f ≫ r) D hd
    (charZero_of_splitBoundary r hb D e he) u y
  have ho : IsOpen (Set.range (abelianFundamentalGroupHom b (s ≫ e.hom) u)) := by
    apply isOpen_abelian_range_of_finite_ker u b y _ D.val.supportComplement.ι hk
    rw [Category.assoc, he]
    apply isOpen_abelian_range_of_finite_ker y b b _ f
      (finite_abelian_kernel_curve_family r f y b)
    rw [Category.assoc, hs, abelianFundamentalGroupHom_id]
    change IsOpen (Set.range (id : TopologicalAbelianization π₁ᵉᵗ(b) → _))
    rw [Set.range_id]
    exact isOpen_univ
  have : IsFiniteEtale e.inv := ⟨⟩
  have h := isOpen_abelian_range_comp u b z (s ≫ e.hom) e.inv ho
    (isOpen_abelianFundamentalGroupHom_range z e.inv u)
  rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at h

include hS hb hs in
/-- The open image condition for the total space follows from the
base reciprocity theorem. -/
theorem OpenImage.of_splitFamily (h : ArithmeticSequence r b) :
    OpenImage (j ≫ f ≫ r) z := by
  have : LocallyOfFiniteType (s ≫ j ≫ f ≫ r) := by
    rw [← Category.assoc j f, ← Category.assoc, hs, Category.id_comp]
    infer_instance
  have := LocallyOfFiniteType.of_comp this
  exact OpenImage.of_map _ z b r s
    (isOpen_abelian_range_section r hS f j hb s hs b z) (h.openImage r b)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
