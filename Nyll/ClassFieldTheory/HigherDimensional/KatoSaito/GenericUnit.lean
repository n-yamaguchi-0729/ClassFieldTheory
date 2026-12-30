/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.UnitGerms
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.GenericRepresentative
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSource

/-! # Evaluating the regular unit on a specified generic fibre -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Order
open AlgebraicGeometry AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}}

open EtaleFundamentalGroups

variable [IsIntegral X] {K : Type u} [Field K] (p : Spec (.of K) ⟶ X)
    [IsDominant p] [IsPreimmersion p]

/-- The map on the generic stalk given by the specified field point. -/
abbrev sourceStalk (p : Spec (.of K) ⟶ X) [IsDominant p] [IsPreimmersion p] :
    X.presheaf.stalk (genericPoint X) ⟶ CommRingCat.of K :=
  CommRingCat.ofHom (genericFieldSourceRingEquiv p).toRingHom

local notation "φ" => sourceStalk p

variable (V : X.Opens) (hv : genericPoint X ∈ V)

theorem generic_fibre_germ :
    V.topIso.inv ≫ (pullback.fst V.ι p).appTop =
      X.presheaf.germ V (genericPoint X) hv ≫ φ ≫
        (Scheme.ΓSpecIso (.of K)).inv ≫ (pullback.snd V.ι p).appTop := by
  let g := V.fromSpecStalkOfMem (genericPoint X) hv
  let r := (genericFieldSourceIso p).hom ≫ g
  have hf : pullback.fst V.ι p = pullback.snd V.ι p ≫ r := by
    rw [← cancel_mono V.ι, pullback.condition, Category.assoc]
    exact congrArg (fun s => pullback.snd V.ι p ≫ s)
      (by rw [show r = (genericFieldSourceIso p).hom ≫ g from rfl, Category.assoc,
        show g ≫ V.ι = _ from V.fromSpecStalkOfMem_ι _ hv,
        genericFieldSourceIso_hom_fromSpecStalk])
  let m := X.presheaf.germ V (genericPoint X) hv
  have h : r ≫ V.toSpecΓ = Spec.map (m ≫ φ) := by
    rw [show r = (genericFieldSourceIso p).hom ≫ g from rfl, Category.assoc,
      show g ≫ V.toSpecΓ = Spec.map m from V.fromSpecStalkOfMem_toSpecΓ _ hv,
      Spec.map_comp]
    rfl
  have e : V.topIso.inv ≫ r.appTop = (m ≫ φ) ≫ (Scheme.ΓSpecIso (.of K)).inv := by
    have he := congrArg (fun f => (Scheme.ΓSpecIso Γ(X, V)).inv ≫ Scheme.Hom.appTop f) h
    rw [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop, ← Category.assoc,
      Iso.inv_hom_id_assoc] at he
    exact he.trans (Scheme.ΓSpecIso_inv_naturality (m ≫ φ)).symm
  rw [hf, Scheme.Hom.comp_appTop, ← Category.assoc, e, Category.assoc, Category.assoc]

theorem unitOpenEquiv_generic (c : (unitSheaf X).obj.obj (op (testObj V))) :
    (restrictUnits p).hom.app (op (testObj V)) c =
      rationalSection p (testObj V)
        ((Units.map ((X.presheaf.germ V (genericPoint X) hv) ≫ φ).hom.toMonoidHom).toAdditive
          (unitOpenEquiv V c)) := by
  apply (unitSections ((Stacks.EtaleCohomology.smallEtaleBaseChange p).obj
    (testObj V))).injective
  apply Additive.toMul.injective
  apply Units.ext
  let a := (unitOpenEquiv V c).toMul.val
  have ha : V.topIso.inv a = (unitSections (testObj V) c).toMul.val :=
    ConcreteCategory.congr_hom V.topIso.hom_inv_id _
  change (pullback.fst V.ι p).appTop (unitSections (testObj V) c).toMul.val = _
  rw [← ha]
  exact ConcreteCategory.congr_hom (generic_fibre_germ p V hv) a

end HigherDimensionalClassFieldTheory.KatoSaito
