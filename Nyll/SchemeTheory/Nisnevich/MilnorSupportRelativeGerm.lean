/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportClosedGerm
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeLift

/-! # Realizing congruence germs by relative Milnor sections -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support CategoryTheory.Limits

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor Order

variable {X : Scheme.{u}}

variable {U : X.Etale} (I : X.IdealSheafData) {d : ℕ}

local notation "𝓕" => absolute (symbolsFunctor d) X
local notation "𝓖" => relative (symbolsFunctor d) I
local notation "ι" => kernel.ι (reduce (symbolsFunctor d) I)

theorem exists_relative_of_reduction_zero (a : K Γ(U.left, ⊤) d)
    (ha : RingMilnor.map ((closedι I).app U).appTop.hom d a = 0) :
    ∃ s : (𝓖).obj.obj (op U), forgetCongruence I U d s = fromGlobal U d a := by
  let q := toSheafify X.smallNisnevichTopology (milnorSections d (closedFibre I))
  have he : (milnorReduction I d).app (op U) (ULift.up a) = 0 := congrArg ULift.up ha
  apply (milnorSequence_exact_sections I d U _).mp
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_naturality X.smallNisnevichTopology (milnorReduction I d)) (op U))
      (ULift.up a)).symm.trans ((congrArg (q.app (op U)) he).trans (map_zero _))

private theorem appLE_congr {Y Z : Scheme.{u}} {f g : Z ⟶ Y} (h : f = g)
    (D : Y.Opens) (hf : ⊤ ≤ f ⁻¹ᵁ D) (hg : ⊤ ≤ g ⁻¹ᵁ D) :
    f.appLE D ⊤ hf = g.appLE D ⊤ hg := by
  subst g
  rfl

/-- Reduction to a closed fibre commutes with passage to an open test. -/
theorem closed_square_reduction_zero {Y Z : Scheme.{u}} (f : Y ⟶ X)
    (D : X.Opens) (i : Z ⟶ D.toScheme) (p : Z ⟶ Y) (he : i ≫ D.ι = p ≫ f)
    (a : K Γ(X, D) d) (ha : RingMilnor.map (f.app D).hom d a = 0) :
    RingMilnor.map i.appTop.hom d (RingMilnor.map D.topIso.inv.hom d a) = 0 := by
  have hi : ⊤ ≤ (i ≫ D.ι) ⁻¹ᵁ D := fun z _ => (i z).property
  have hp : ⊤ ≤ (p ≫ f) ⁻¹ᵁ D := he ▸ hi
  have h : ⊤ ≤ D.ι ⁻¹ᵁ D := D.ι_preimage_self.ge
  have hd : D.topIso.inv = D.ι.appLE D ⊤ h := by rw [Opens.ι_appLE]; rfl
  have e : D.topIso.inv ≫ i.appTop = f.app D ≫ p.appLE _ ⊤ hp :=
    (congrArg (fun k => k ≫ i.appTop) hd).trans <|
    (congrArg (fun m => D.ι.appLE D ⊤ h ≫ m) (Hom.app_eq_appLE i (U := ⊤))).trans <|
    (Hom.appLE_comp_appLE i D.ι D ⊤ ⊤ h le_rfl).trans
      ((appLE_congr he D hi hp).trans (Hom.comp_appLE p f D ⊤ hp))
  rw [← AddMonoidHom.comp_apply, ← RingMilnor.map_comp, ← CommRingCat.hom_comp, e,
    CommRingCat.hom_comp, RingMilnor.map_comp, AddMonoidHom.comp_apply, ha, map_zero]

theorem closed_test_reduction_zero (D : U.left.Opens) (a : K Γ(U.left, D) d)
    (ha : RingMilnor.map (((closedι I).app U).app D).hom d a = 0) :
    RingMilnor.map ((closedι I).app (openTest U D)).appTop.hom d
      (RingMilnor.map D.topIso.inv.hom d a) = 0 :=
  closed_square_reduction_zero ((closedι I).app U) D
    ((closedι I).app (openTest U D)) ((closedFibre I).map (openInclusion U D))
      ((closedι I).naturality (openInclusion U D)).symm a ha

theorem closed_open_reduction_zero (D : X.Opens) (a : K Γ(X, D) d)
    (ha : RingMilnor.map (I.subschemeι.app D).hom d a = 0) :
    RingMilnor.map ((closedι I).app (testObj D)).appTop.hom d
      (RingMilnor.map D.topIso.inv.hom d a) = 0 :=
  closed_square_reduction_zero I.subschemeι D
    (pullback.fst D.ι I.subschemeι) (pullback.snd D.ι I.subschemeι)
      pullback.condition a ha

theorem exists_relative_germ (x : U.left) (hx : x ∈ (I.comap U.hom).support)
    (a : K (U.left.presheaf.stalk x) d)
    (ha : a ∈ congruence ((I.comap U.hom).stalkIdeal x) d) :
    ∃ (D : U.left.Opens) (h : x ∈ D) (b : K Γ(U.left, D) d)
      (s : (𝓖).obj.obj (op (openTest U D))),
      RingMilnor.map (U.left.presheaf.germ D x h).hom d b = a ∧
      forgetCongruence I _ d s = milnorTestSection U D d b := by
  have : IsClosedImmersion ((closedι I).app U) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst U.hom I.subschemeι))
  obtain ⟨D, h, b, hb, hc⟩ := exists_zero_reduction_germ ((closedι I).app U) x hx a ha
  obtain ⟨s, hs⟩ := exists_relative_of_reduction_zero I _ (closed_test_reduction_zero I D b hc)
  exact ⟨D, h, b, s, hb, hs⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
