/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBranchModel
public import Nyll.SchemeTheory.Nisnevich.MilnorBranchNormSquare

/-! # The dominant map between two normalized point closures -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}}

open Stacks.Chow

attribute [local instance] isIntegral_integralComponentAt

namespace NormalizedComponent

variable {p : X} {q : Y}

variable (A : NormalizedComponent p) (B : NormalizedComponent q) (f : Y ⟶ X)
    (e : f q = p)

/-- Map to the chosen normalized closure of the image point. -/
def map : B.scheme ⟶ A.scheme :=
  A.lift (B.inclusion ≫ f) ((congrArg f B.generic).trans e)

theorem map_inclusion : A.map B f e ≫ A.inclusion = B.inclusion ≫ f :=
  A.lift_inclusion _ _

theorem map_dense : DenseRange (A.map B f e) := A.lift_dense _ _

instance [IsFinite f] : IsFinite (A.map B f e) := by
  have : IsFinite (A.map B f e ≫ A.inclusion) := by rw [map_inclusion]; infer_instance
  exact IsFinite.of_comp _ A.inclusion

theorem map_over (b : B.scheme) :
    A.inclusion (A.map B f e b) = f (B.inclusion b) :=
  congrArg (fun g : B.scheme ⟶ X => g b) (A.map_inclusion B f e)

theorem map_unique (k : B.scheme ⟶ A.scheme) (h : k ≫ A.inclusion = B.inclusion ≫ f) :
    k = A.map B f e :=
  A.lift_unique _ _ k h

theorem map_projection (T : NormalizedComponent (f q)) :
    T.map B f rfl ≫ T.projection = B.projection ≫ integralComponentMap f q := by
  rw [← cancel_mono (integralComponentAt (f q)).subschemeι, Category.assoc,
    Category.assoc, integralComponentMap_subschemeι]
  exact (T.map_inclusion B f rfl).trans (Category.assoc _ _ _)

theorem map_field (T : NormalizedComponent (f q))
    (hf : DenseRange (integralComponentMap f q)) :
    ((T.map B f rfl).denseFieldMap (T.map_dense B f rfl)).comp
        (T.projection.denseFieldMap T.birational.isDominant.denseRange) =
      (B.projection.denseFieldMap B.birational.isDominant.denseRange).comp
        ((integralComponentMap f q).denseFieldMap hf) :=
  denseFieldMap_square _ _ _ _ (map_projection B f T) T.birational.isDominant.denseRange
    B.birational.isDominant.denseRange hf (T.map_dense B f rfl)

theorem map_norm (T : NormalizedComponent (f q))
    (hf : DenseRange (integralComponentMap f q))
    (a : (integralComponentAt q).subscheme.functionFieldˣ) :
    denseFieldNorm (T.map B f rfl) (T.map_dense B f rfl)
        (Units.map (B.projection.denseFieldMap B.birational.isDominant.denseRange).toMonoidHom a) =
      Units.map (T.projection.denseFieldMap T.birational.isDominant.denseRange).toMonoidHom
        (denseFieldNorm (integralComponentMap f q) hf a) :=
  denseFieldNorm_birational _ _ _ _ (map_projection B f T) T.birational B.birational
    hf (T.map_dense B f rfl) a

end NormalizedComponent

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
