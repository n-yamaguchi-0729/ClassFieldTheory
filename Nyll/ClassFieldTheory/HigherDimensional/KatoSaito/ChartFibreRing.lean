/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.AffineChart
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.RationalSections
public import Nyll.SchemeTheory.Affine.UnramifiedGenericFiber

/-! # The generic fibre of an integral affine étale chart

For a domain étale over an integral base, an element of the direct
image of generic units is a unit in the fraction field of that domain.
All maps are evaluated using the actual scheme pullback. -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Affine

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S]

local notation "X" => Spec (CommRingCat.of R)
local notation "V" => chart R S
local notation "ι" => CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of S)))

variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap R K))
variable [IsDomain R] [IsDomain S]
    (E : Type u) [Field E] [Algebra S E] [IsFractionRing S E]
    [Algebra R E] [IsScalarTower R S E] [Algebra K E] [IsScalarTower R K E]

/-- Evaluate global functions on the fibre in the fraction field. -/
def fibreRingIso : Γ(pullback (V).hom η, ⊤) ≅ CommRingCat.of E :=
  let h := EtaleFundamentalGroups.isPullback_spec_unramified_generic R S K E
  Scheme.Γ.mapIso h.isoPullback.op ≪≫ Scheme.ΓSpecIso (CommRingCat.of E)

private theorem eval_appTop_of_comp_spec {A B : Type u} [CommRing A] [CommRing B]
    {Y : Scheme.{u}} (f : Spec (.of B) ⟶ Y) (g : Y ⟶ Spec (.of A)) (k : A →+* B)
    (h : f ≫ g = Spec.map (CommRingCat.ofHom k)) (a : A) :
    (Scheme.ΓSpecIso (.of B)).hom
      (f.appTop (g.appTop ((Scheme.ΓSpecIso (.of A)).inv a))) = k a := by
  have he : (Scheme.ΓSpecIso (.of A)).inv ≫ g.appTop ≫ f.appTop ≫
      (Scheme.ΓSpecIso (.of B)).hom = CommRingCat.ofHom k := by
    rw [← Category.assoc g.appTop, ← Scheme.Hom.comp_appTop, h,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom he a

theorem fibreRingIso_fst (b : S) :
    (fibreRingIso R S K E).hom ((pullback.fst (V).hom η).appTop (ι b)) =
      algebraMap S E b :=
  let h := EtaleFundamentalGroups.isPullback_spec_unramified_generic R S K E
  eval_appTop_of_comp_spec _ _ _ h.isoPullback_hom_fst b

theorem fibreRingIso_snd (a : K) :
    (fibreRingIso R S K E).hom ((pullback.snd (V).hom η).appTop
      ((Scheme.ΓSpecIso (.of K)).inv a)) = algebraMap K E a :=
  let h := EtaleFundamentalGroups.isPullback_spec_unramified_generic R S K E
  eval_appTop_of_comp_spec _ _ _ h.isoPullback_hom_snd a

/-- The section isomorphism for the direct image on an affine chart. -/
def fibreUnitsEquiv :
    (rationalUnits η).obj.obj (op V) ≃+ Additive Eˣ :=
  (unitSections ((Stacks.EtaleCohomology.smallEtaleBaseChange η).obj V)).trans
    (Units.mapEquiv (fibreRingIso R S K E).commRingCatIsoToRingEquiv.toMulEquiv).toAdditive

theorem fibreUnitsEquiv_val (s : (rationalUnits η).obj.obj (op V)) :
    (fibreUnitsEquiv R S K E s).toMul.val =
      (fibreRingIso R S K E).hom (fibreValue η V s) := rfl

theorem fibreUnitsEquiv_scalar (a : Additive Kˣ) :
    (fibreUnitsEquiv R S K E (rationalSection η V a)).toMul.val =
      algebraMap K E a.toMul.val :=
  fibreRingIso_snd R S K E a.toMul.val

end HigherDimensionalClassFieldTheory.KatoSaito.Affine
