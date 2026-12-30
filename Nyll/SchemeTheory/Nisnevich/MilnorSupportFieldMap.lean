/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCentre
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCriterion
import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality

/-! # Milnor classes under pointed changes of chart

A pointed chart gives a residue-field isomorphism compatible with the
two residues. Restriction to a smaller chart preserves an equality of
residues of rational functions and generic values of sections.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V : X.Etale}
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

open RingMilnor

variable {n : ℕ}

local notation "𝓕" => absolute (symbolsFunctor (n + 1)) X

variable [IsIntegral X] [IsIntegral U.left]

/-- The structural map viewed as a scheme morphism. -/
abbrev schemeMap (U : X.Etale) : U.left ⟶ X := U.hom

instance schemeMap_etale (U : X.Etale) : Etale (schemeMap U) := U.prop

/-- Pull a rational Milnor class to a test chart. -/
def pullField (U : X.Etale) [IsIntegral U.left] (d : ℕ) :
    K X.functionField d →+ K U.left.functionField d :=
  RingMilnor.map ((schemeMap U).denseFieldMap (denseRange_of_etale (schemeMap U))) d

theorem pullField_comp [IsIntegral V.left] (f : V ⟶ U) (d : ℕ) (a : K X.functionField d) :
    RingMilnor.map (f.left.denseFieldMap (dense_left f)) d (pullField U d a) =
      pullField V d a := by
  have e : f.left ≫ schemeMap U = schemeMap V := MorphismProperty.Over.w f
  have he : (f.left.denseFieldMap (dense_left f)).comp
      ((schemeMap U).denseFieldMap (denseRange_of_etale (schemeMap U))) =
        (schemeMap V).denseFieldMap (denseRange_of_etale (schemeMap V)) :=
    (EtaleFundamentalGroups.functionFieldMap_comp_of_dense (schemeMap U)
      (denseRange_of_etale (schemeMap U)) f.left (dense_left f)).trans
        (Hom.functionFieldMap_congr _ _ e _ _)
  rw [pullField, pullField, ← AddMonoidHom.comp_apply, ← RingMilnor.map_comp, he]

variable {x : closedPoints X} {y : U.left}

omit [IsIntegral X] [IsIntegral U.left] in
theorem Centre.onOpens_le {z : V.left} (c : Centre U x y) (b : Centre V x z)
    (f : V ⟶ U) : awayPoint z ≤ f.left ⁻¹ᵁ awayPoint y := by
  intro t ht
  apply c.preimage
  change U.hom (f.left t) ∈ punctured {x}
  have e : U.hom (f.left t) = V.hom t :=
    congrArg (fun j : V.left ⟶ X => j t) (MorphismProperty.Over.w f)
  rw [e]
  exact b.outside ht

theorem Centre.dvr (c : Centre U x y) [IsDiscreteValuationRing (X.presheaf.stalk x.val)] :
    IsDiscreteValuationRing (U.left.presheaf.stalk y) := by
  have : IsDiscreteValuationRing (X.presheaf.stalk (schemeMap U y)) := by
    rw [show schemeMap U y = x.val from c.over]
    infer_instance
  exact dvr_of_etale (schemeMap U) y

private theorem exists_stalkResidue_equiv (q : X) (r : U.left) (h : schemeMap U r = q)
    [IsDiscreteValuationRing (X.presheaf.stalk q)]
    [IsDiscreteValuationRing (U.left.presheaf.stalk r)]
    (hb : Function.Bijective ((schemeMap U).residueFieldMap r).hom) (n : ℕ) :
    ∃ e : K (X.residueField q) n ≃+ K (U.left.residueField r) n,
      ∀ a, stalkResidue r n (pullField U (n + 1) a) = e (stalkResidue q n a) := by
  subst q
  exact ⟨AddEquiv.ofBijective _ (map_bijective n _ hb), stalkResidue_pullback (schemeMap U) r n⟩

theorem Centre.exists_residue_equiv (c : Centre U x y)
    [IsDiscreteValuationRing (X.presheaf.stalk x.val)]
    [IsDiscreteValuationRing (U.left.presheaf.stalk y)] (n : ℕ) :
    ∃ e : K (X.residueField x.val) n ≃+ K (U.left.residueField y) n,
      ∀ a, stalkResidue y n (pullField U (n + 1) a) = e (stalkResidue x.val n a) :=
  exists_stalkResidue_equiv x.val y c.over c.residue_bijective n

theorem centre_residue_pull [IsIntegral V.left] {z : V.left}
    [IsDiscreteValuationRing (U.left.presheaf.stalk y)]
    [IsDiscreteValuationRing (V.left.presheaf.stalk z)] (f : V ⟶ U) (hy : f.left z = y)
    (i : awayPoint z ≤ f.left ⁻¹ᵁ awayPoint y)
    (a : K X.functionField (n + 1)) (s : (𝓕).obj.obj (op (openTest U (awayPoint y))))
    (he : stalkResidue y n (pullField U (n + 1) a) =
      stalkResidue y n (value U (generic_mem_awayPoint y) (n + 1) s)) :
    stalkResidue z n (pullField V (n + 1) a) =
      stalkResidue z n (value V (generic_mem_awayPoint z) (n + 1)
        ((𝓕).obj.map (onOpens f i).op s)) := by
  subst y
  have := etale_left f
  rw [value_onOpens f i _ (generic_mem_awayPoint _), ← pullField_comp f,
    stalkResidue_pullback f.left z n, stalkResidue_pullback f.left z n, he]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
