/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGeneric
public import Nyll.SchemeTheory.Nisnevich.PointIso
public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceRestrictionSymbols

/-! # Generic Milnor classes on an étale test scheme

For an integral test scheme the generic comparison computes classes
given on ambient objects without changing any of their symbols. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor
open Scheme.Etale (smallEtaleCompose)

variable {X : Scheme.{u}} (P : X.Etale) {U V : P.left.Opens} {d : ℕ}

local notation "M" => milnorSections d (underlying X)
local notation "F" => Functor.obj (restrictSheaf P) (absolute (symbolsFunctor d) X)
local notation "T" W:max => Functor.obj (smallEtaleCompose P.hom) (testObj W)

/-- A class of functions on an open of an étale test scheme, viewed in
the restriction of the ambient Nisnevich sheaf. -/
def milnorTestSection (U : P.left.Opens) (d : ℕ) :
    K Γ(P.left, U) d →+
      ((restrictSheaf P).obj (absolute (symbolsFunctor d) X)).obj.obj (op (testObj U)) :=
  ((toSheafify X.smallNisnevichTopology (milnorSections d (underlying X))).app
    (op (T U))).hom.comp (milnorOpenRaw U d).toAddMonoidHom

theorem restrictAbsoluteIso_milnorTestSection (a : K Γ(P.left, U) d) :
    (restrictAbsoluteIso P (symbolsFunctor d)).hom.hom.app (op (testObj U))
      (milnorTestSection P U d a) = milnorOpenSection U d a :=
  restrictAbsoluteIso_class P d (testObj U) (milnorOpenRaw U d a)

theorem milnorTestSection_res (i : U ≤ V) (a : K Γ(P.left, V) d) :
    (F).obj.map (testMap i).op (milnorTestSection P V d a) =
      milnorTestSection P U d
        (RingMilnor.map (P.left.presheaf.map (homOfLE i).op).hom d a) := by
  let e := restrictAbsoluteIso P (symbolsFunctor d)
  apply (ConcreteCategory.bijective_of_isIso (e.hom.hom.app (op (testObj U)))).injective
  rw [NatTrans.naturality_apply e.hom.hom]
  rw [restrictAbsoluteIso_milnorTestSection, restrictAbsoluteIso_milnorTestSection,
    milnorOpenSection_res]

variable [IsIntegral P.left]

local notation "η" => genericPoint P.left

theorem exists_milnorTestSection (h : η ∈ U) (s : (F).obj.obj (op (testObj U))) :
    ∃ (V : P.left.Opens) (_ : η ∈ V) (i : V ≤ U) (a : K Γ(P.left, V) d),
      milnorTestSection P V d a = (F).obj.map (testMap i).op s := by
  let t := toSheafify X.smallNisnevichTopology (M)
  obtain ⟨V, hv, i, b, hb⟩ := covering_contains_testMap_over (Y := P.left) P.hom h _
    (Presheaf.imageSieve_mem X.smallNisnevichTopology t (U := op (T U)) s)
  obtain ⟨a, rfl⟩ := (milnorOpenRaw V d).surjective b
  exact ⟨V, hv, i, a, hb⟩

/-- The generic comparison for the restriction of the ambient Milnor sheaf. -/
def milnorGenericEquivTest (d : ℕ) :
    PointH ((restrictSheaf P).obj (absolute (symbolsFunctor d) X)) (η) 0 ≃+
      K P.left.functionField d :=
  (pointMapEquiv (restrictAbsoluteIso P (symbolsFunctor d)) (η) 0).trans
    (milnorGenericEquiv P.left d)

theorem milnorGenericEquivTest_section (h : η ∈ U) (a : K Γ(P.left, U) d) :
    milnorGenericEquivTest P d (genericSection (F) U h (milnorTestSection P U d a)) =
      RingMilnor.map (P.left.presheaf.germ U (η) h).hom d a := by
  rw [milnorGenericEquivTest, AddEquiv.trans_apply, pointMapEquiv_apply, genericSection_natural,
    restrictAbsoluteIso_milnorTestSection, milnorGenericEquiv_section]

theorem milnorGenericEquivTest_symm_germ (h : η ∈ U) (a : K Γ(P.left, U) d) :
    (milnorGenericEquivTest P d).symm (RingMilnor.map (P.left.presheaf.germ U (η) h).hom d a) =
      genericSection (F) U h (milnorTestSection P U d a) :=
  (milnorGenericEquivTest P d).symm_apply_eq.mpr (milnorGenericEquivTest_section P h a).symm

end AlgebraicGeometry.Scheme.Nisnevich
