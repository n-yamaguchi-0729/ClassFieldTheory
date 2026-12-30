/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorCongruencePresheaf
public import Nyll.SchemeTheory.Nisnevich.GenericRefinement
public import Mathlib.CategoryTheory.Sites.LocallyInjective

/-! # Milnor sections on open test schemes

The Zariski group of the ring of functions maps to the Nisnevich
sheaf. At a generic point every section has such a representative
and vanishing of representatives is detected on a smaller open. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor

variable {X : Scheme.{u}} {U V : X.Opens} {d : ℕ}

local notation "M" => milnorSections d (underlying X)
local notation "F" => absolute (symbolsFunctor d) X

/-- A raw section of the symbol presheaf expressed in the ring of functions on an open. -/
def milnorOpenRaw (U : X.Opens) (d : ℕ) :
    K Γ(X, U) d ≃+ (milnorSections d (underlying X)).obj (op (testObj U)) :=
  ((symbolsFunctor d).mapIso U.topIso.symm).addCommGroupIsoToAddEquiv.trans AddEquiv.ulift.symm

theorem milnorOpenRaw_res (i : U ≤ V) (a : K Γ(X, V) d) :
    (M).map (testMap i).op (milnorOpenRaw V d a) =
      milnorOpenRaw U d (RingMilnor.map (X.presheaf.map (homOfLE i).op).hom d a) := by
  have e : X.presheaf.map (homOfLE i).op ≫ U.topIso.inv =
      V.topIso.inv ≫ (X.homOfLE i).appTop := X.restrictFunctorΓ.inv.naturality (homOfLE i).op
  have e' := congrArg CommRingCat.Hom.hom e
  simp only [CommRingCat.hom_comp] at e'
  change ULift.up (RingMilnor.map (X.homOfLE i).appTop.hom d
      (RingMilnor.map V.topIso.inv.hom d a)) = ULift.up (RingMilnor.map U.topIso.inv.hom d
      (RingMilnor.map (X.presheaf.map (homOfLE i).op).hom d a))
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← RingMilnor.map_comp,
    ← RingMilnor.map_comp, e']

/-- The section of the absolute Nisnevich sheaf represented by a Milnor class on an open. -/
def milnorOpenSection (U : X.Opens) (d : ℕ) :
    K Γ(X, U) d →+ (absolute (symbolsFunctor d) X).obj.obj (op (testObj U)) :=
  ((toSheafify X.smallNisnevichTopology (milnorSections d (underlying X))).app
    (op (testObj U))).hom.comp (milnorOpenRaw U d).toAddMonoidHom

theorem milnorOpenSection_res (i : U ≤ V) (a : K Γ(X, V) d) :
    (F).obj.map (testMap i).op (milnorOpenSection V d a) =
      milnorOpenSection U d (RingMilnor.map (X.presheaf.map (homOfLE i).op).hom d a) := by
  let t := toSheafify X.smallNisnevichTopology (M)
  exact (ConcreteCategory.congr_hom (t.naturality (testMap i).op).symm
    (milnorOpenRaw V d a)).trans (congrArg (t.app _) (milnorOpenRaw_res i a))

variable [IsIntegral X]

theorem exists_milnorOpenSection (h : genericPoint X ∈ U) (s : (F).obj.obj (op (testObj U))) :
    ∃ (V : X.Opens) (_ : genericPoint X ∈ V) (i : V ≤ U) (a : K Γ(X, V) d),
      milnorOpenSection V d a = (F).obj.map (testMap i).op s := by
  let t := toSheafify X.smallNisnevichTopology (M)
  obtain ⟨V, hv, i, b, hb⟩ := covering_contains_testMap h _
    (Presheaf.imageSieve_mem X.smallNisnevichTopology t (U := op (testObj U)) s)
  obtain ⟨a, rfl⟩ := (milnorOpenRaw V d).surjective b
  exact ⟨V, hv, i, a, hb⟩

theorem milnorOpenSection_eventually_zero (h : genericPoint X ∈ U) (a : K Γ(X, U) d)
    (ha : milnorOpenSection U d a = 0) :
    ∃ (V : X.Opens) (_ : genericPoint X ∈ V) (i : V ≤ U),
      RingMilnor.map (X.presheaf.map (homOfLE i).op).hom d a = 0 := by
  let t := toSheafify X.smallNisnevichTopology (M)
  have he : t.app (op (testObj U)) (milnorOpenRaw U d a) = t.app (op (testObj U)) 0 :=
    ha.trans (map_zero _).symm
  obtain ⟨V, hv, i, hi⟩ := covering_contains_testMap h _
    (Presheaf.equalizerSieve_mem X.smallNisnevichTopology t _ _ he)
  refine ⟨V, hv, i, (milnorOpenRaw V d).map_eq_zero_iff.mp ?_⟩
  exact (milnorOpenRaw_res i a).symm.trans (hi.trans (map_zero _))

end AlgebraicGeometry.Scheme.Nisnevich
