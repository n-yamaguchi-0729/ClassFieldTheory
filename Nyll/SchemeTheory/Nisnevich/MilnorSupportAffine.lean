/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorCongruencePresheaf
public import Nyll.SchemeTheory.Nisnevich.Coefficients
public import Nyll.SchemeTheory.Nisnevich.SplitEvaluation

/-! # Milnor sections of affine étale objects

On the spectrum of a field the map from Milnor K-theory to the sections
of its Nisnevich sheaf is an isomorphism. Over a general ring we use the
same map without any injectivity assumption.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite RingMilnor CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
    (p : Spec (.of R) ⟶ X) [Etale p] (n : ℕ)

local notation "P" => milnorSections n (underlying X)
local notation "F" => absolute (symbolsFunctor n) X

theorem map_bijective (f : R →+* S) (hf : Function.Bijective f) :
    Function.Bijective (RingMilnor.map f n) := by
  have : IsIso (CommRingCat.ofHom f) := (ConcreteCategory.isIso_iff_bijective _).mpr hf
  exact ConcreteCategory.bijective_of_isIso ((symbolsFunctor n).map (CommRingCat.ofHom f))

/-- Un-sheafified sections on an affine object, expressed using its coordinate ring. -/
def rawClass : K R n ≃+ (P).obj (op (Etale.mk p)) :=
  (AddEquiv.ofBijective (RingMilnor.map (ΓSpecIso (.of R)).inv.hom n)
    (ConcreteCategory.bijective_of_isIso ((symbolsFunctor n).map (ΓSpecIso (.of R)).inv))).trans
      AddEquiv.ulift.symm

/-- A Milnor class on the coordinate ring defines a section of its Nisnevich sheaf. -/
def affineClass : K R n →+ (F).obj.obj (op (Etale.mk p)) :=
  ((toSheafify X.smallNisnevichTopology (P)).app (op (Etale.mk p))).hom.comp
    (rawClass p n).toAddMonoidHom

theorem affineClass_natural (q : Spec (.of S) ⟶ X) [Etale q]
    (r : Etale.mk q ⟶ Etale.mk p) (f : R →+* S)
    (hr : r.left = Spec.map (CommRingCat.ofHom f)) (a : K R n) :
    (F).obj.map r.op (affineClass p n a) = affineClass q n (RingMilnor.map f n a) := by
  let t := toSheafify X.smallNisnevichTopology (P)
  have ht : (P).map r.op (rawClass p n a) = rawClass q n (RingMilnor.map f n a) := by
    change ULift.up (RingMilnor.map r.left.appTop.hom n
        (RingMilnor.map (ΓSpecIso (.of R)).inv.hom n a)) =
      ULift.up (RingMilnor.map (ΓSpecIso (.of S)).inv.hom n (RingMilnor.map f n a))
    have e := congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_naturality (CommRingCat.ofHom f))
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at e
    rw [hr, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← RingMilnor.map_comp,
      ← RingMilnor.map_comp, e]
  exact (ConcreteCategory.congr_hom (t.naturality r.op).symm (rawClass p n a)).trans
    (congrArg (t.app _) ht)

variable {L : Type u} [Field L] (q : Spec (.of L) ⟶ X) [Etale q]

theorem affineClass_bijective_of_field :
    Function.Bijective (affineClass q n) :=
  (toSheafify_bijective_of_field (U := Etale.mk q) (Iso.refl _) (P)).comp
    (rawClass q n).bijective

/-- The actual degree-zero Nisnevich cohomology of a field test object. -/
def fieldCohomologyEquiv : cohomology (Etale.mk q) (F) 0 ≃+ K L n :=
  (cohomologyZeroEquiv _ _).trans
    (AddEquiv.ofBijective (affineClass q n) (affineClass_bijective_of_field n q)).symm

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
