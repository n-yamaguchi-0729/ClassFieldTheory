/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBranchMorphism
public import Nyll.SchemeTheory.Nisnevich.MilnorBranchPointed
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportGeometry

/-! # Reading a normalized branch in an integral étale neighbourhood

For a branch point `s` on the normalization of a point closure in `X`,
use an integral open neighbourhood in the base change of a Nisnevich
neighbourhood. Its generic point determines the point closure in the
cover. Its centre determines a point on that closure's normalization.
-/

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

/-- A pointed integral chart over one branch of the lower curve. -/
structure Chart (A : NormalizedComponent p) (f : Y ⟶ X) (s : A.scheme) (y : Y) where
  /-- The integral neighbourhood on the fibre product. -/
  scheme : Scheme.{u}
  /-- The map to the covering scheme. -/
  ambient : scheme ⟶ Y
  /-- The map to the normalized lower curve. -/
  base : scheme ⟶ A.scheme
  /-- The maps agree over the base scheme. -/
  square : ambient ≫ f = base ≫ A.inclusion
  /-- Integral neighbourhood. -/
  integral : IsIntegral scheme
  /-- Étale projection to the normalized curve. -/
  etale : Etale base
  /-- Point over the prescribed branch point. -/
  centre : scheme
  /-- Its image on the covering scheme. -/
  ambient_centre : ambient centre = y
  /-- Its image on the normalized curve. -/
  base_centre : base centre = s
  /-- Trivial residue extension at the centre. -/
  residue_surjective : Function.Surjective (base.residueFieldMap centre).hom

attribute [instance] Chart.integral Chart.etale

variable {A : NormalizedComponent p} {f : Y ⟶ X} {s : A.scheme} {y : Y}

namespace Chart

variable (c : A.Chart f s y)

instance : IsNormal c.scheme := isNormal_of_etale c.base

/-- The point of the covering scheme whose closure contains this branch. -/
def point : Y := c.ambient (genericPoint c.scheme)

theorem specializes : c.point ⤳ y :=
  ((genericPoint_specializes c.centre).map c.ambient.continuous).trans
    (specializes_of_eq c.ambient_centre)

theorem image : f c.point = p := by
  change (c.ambient ≫ f) (genericPoint c.scheme) = p
  rw [c.square, Scheme.Hom.comp_apply, c.base.map_genericPoint_of_denseRange
    (denseRange_of_etale c.base), A.generic]

/-- A chart is locally reached from every claimed upper branch over its centre. -/
def Covers : Prop :=
  ∀ {q : Y} (B : NormalizedComponent q) (e : f q = p) (t : B.scheme),
    B.inclusion t = y → A.map B f e t = s →
      ∃ (D : Scheme.{u}) (j : D ⟶ B.scheme) (l : D ⟶ c.scheme) (a : D),
        IsIntegral D ∧ IsOpenImmersion j ∧ j a = t ∧ l a = c.centre ∧
        l ≫ c.ambient = j ≫ B.inclusion ∧ l ≫ c.base = j ≫ A.map B f e

theorem lift_map (B : NormalizedComponent c.point) :
    B.lift c.ambient rfl ≫ A.map B f c.image = c.base := by
  have h : (c.ambient ≫ f) (genericPoint c.scheme) = p := c.image
  refine (A.existsUnique_lift (c.ambient ≫ f) h).unique ?_ c.square.symm
  rw [Category.assoc, map_inclusion, ← Category.assoc]
  exact congrArg (fun k => k ≫ f) (B.lift_inclusion c.ambient rfl)

theorem exists_over (B : NormalizedComponent c.point) :
    ∃ t : B.scheme, B.inclusion t = y ∧ A.map B f c.image t = s :=
  ⟨B.lift c.ambient rfl c.centre,
    (congrArg (fun k : c.scheme ⟶ Y => k c.centre) (B.lift_inclusion c.ambient rfl)).trans
      c.ambient_centre,
    (congrArg (fun k : c.scheme ⟶ A.scheme => k c.centre) (c.lift_map B)).trans c.base_centre⟩

end Chart

end NormalizedComponent

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
