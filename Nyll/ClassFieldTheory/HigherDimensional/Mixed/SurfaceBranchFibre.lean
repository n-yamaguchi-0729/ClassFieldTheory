/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersPushSum
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveBranchSum
public import Nyll.SchemeTheory.Nisnevich.MilnorBranchMorphism

/-! # Regrouping branches above a closed point of a finite image -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport

attribute [local instance] isIntegral_integralComponentAt

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (c : PointOne Y)
    (B : NormalizedComponent c.val) (x : closedPoints X)

/-- The closed points of the normalization above a point of the image. -/
abbrev NormalizedFibre := {t : closedPoints B.scheme // f (B.inclusion t.val) = x.val}

/-- The normalization fibre as the union of the fibres above each intermediate point. -/
def joinBranchFibre :
    (Σ y : CurveImageFibre f c x, CurveBranchesAbove c B.projection y.val) →
      NormalizedFibre f c B x :=
  fun t => ⟨t.2.val, (congrArg f t.2.property).trans t.1.property.1⟩

theorem joinBranchFibre_injective : Function.Injective (joinBranchFibre f c B x) := by
  rintro ⟨y, t⟩ ⟨z, s⟩ he
  have h : t.val = s.val := congrArg Subtype.val he
  have hy : y = z := Subtype.ext (Subtype.ext (t.property.symm.trans
    ((congrArg (fun b : closedPoints B.scheme => B.inclusion b.val) h).trans s.property)))
  subst z
  exact congrArg (Sigma.mk y) (Subtype.ext h)

variable [JacobsonSpace Y]

theorem joinBranchFibre_surjective : Function.Surjective (joinBranchFibre f c B x) := by
  rintro ⟨t, ht⟩
  have hs : c.val ⤳ B.inclusion t.val := by
    have hg := (genericPoint_specializes t.val).map B.inclusion.continuous
    rwa [B.generic] at hg
  exact ⟨⟨⟨B.inclusion.onClosedPoints t, ht, hs⟩, t, rfl⟩, rfl⟩

/-- Reindex the branch sum without choosing an ordering of the fibre. -/
def normalizedFibreEquiv :
    (Σ y : CurveImageFibre f c x, CurveBranchesAbove c B.projection y.val) ≃
      NormalizedFibre f c B x :=
  Equiv.ofBijective _ ⟨joinBranchFibre_injective f c B x, joinBranchFibre_surjective f c B x⟩

variable [IsFinite f]

theorem normalizedFibre_finite : Finite (NormalizedFibre f c B x) := by
  have := curveImageFibre_finite f c x
  have : ∀ y : CurveImageFibre f c x, Finite (CurveBranchesAbove c B.projection y.val) :=
    fun y => curveBranchesAbove_finite c B.projection y.val
  exact Finite.of_surjective _ (normalizedFibreEquiv f c B x).surjective

theorem finsum_normalizedFibre {A : Type v} [AddCommGroup A] (g : NormalizedFibre f c B x → A) :
    (∑ᶠ t, g t) = ∑ᶠ y : CurveImageFibre f c x,
      ∑ᶠ b : CurveBranchesAbove c B.projection y.val, g (joinBranchFibre f c B x ⟨y, b⟩) := by
  classical
  have := curveImageFibre_finite f c x
  let := Fintype.ofFinite (CurveImageFibre f c x)
  let : ∀ y : CurveImageFibre f c x, Fintype (CurveBranchesAbove c B.projection y.val) :=
    fun y => @Fintype.ofFinite _ (curveBranchesAbove_finite c B.projection y.val)
  rw [← finsum_comp_equiv (normalizedFibreEquiv f c B x) (f := g)]
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
