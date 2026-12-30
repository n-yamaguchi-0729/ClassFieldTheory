/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.REquivalence

/-! # Pulling chains of projective lines back to a fibre -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {X Y Z B : Scheme.{u}} {f : X ⟶ Y} {p : B ⟶ Y} {u : Z ⟶ X} {g : Z ⟶ B}
    {E : Type u} [Field E] {x y : Spec (.of E) ⟶ X}

/-- Lift an R-equivalence to the base change above a chosen point of the new base. -/
theorem REquivalent.pullback (h : REquivalent f x y) (hp : IsPullback g u p f)
    (a b : Spec (.of E) ⟶ Z) (ha : a ≫ u = x) (hb : b ≫ u = y)
    (he : a ≫ g = b ≫ g) : REquivalent g a b := by
  induction h generalizing a b with
  | refl =>
    have e := hp.hom_ext he (ha.trans hb.symm)
    rw [e]
    exact .refl _
  | line m t hm v w hv hw =>
    have ht : (a ≫ g) ≫ p = t := by
      rw [Category.assoc, hp.w, ← Category.assoc, ha, Category.assoc, hm,
        ← Category.assoc, hv, Category.id_comp]
    let r := ProjSpace.π E 1 ≫ a ≫ g
    have hr : r ≫ p = m ≫ f := by
      unfold r
      rw [Category.assoc, ht, hm]
    let l := hp.lift r m hr
    have hl : l ≫ g = r := hp.lift_fst _ _ _
    have hu : l ≫ u = m := hp.lift_snd _ _ _
    have h₁ : v ≫ l = a := hp.hom_ext
      (by rw [Category.assoc, hl, show r = ProjSpace.π E 1 ≫ a ≫ g from rfl,
        ← Category.assoc, hv, Category.id_comp])
      (by rw [Category.assoc, hu, ha])
    have h₂ : w ≫ l = b := hp.hom_ext
      (by rw [Category.assoc, hl, show r = ProjSpace.π E 1 ≫ a ≫ g from rfl,
        ← Category.assoc, hw, Category.id_comp, he])
      (by rw [Category.assoc, hu, hb])
    have e := REquivalent.line l (a ≫ g) hl v w hv hw
    rwa [h₁, h₂] at e
  | @trans x y z h₁ _ s t =>
    have hr : (a ≫ g) ≫ p = y ≫ f := by
      rw [Category.assoc, hp.w, ← Category.assoc, ha, h₁.comp_eq]
    let c := hp.lift (a ≫ g) y hr
    have hcg : c ≫ g = a ≫ g := hp.lift_fst _ _ _
    have hcu : c ≫ u = y := hp.lift_snd _ _ _
    exact (s a c ha hcu hcg.symm).trans (t c b hcu hb (hcg.trans he))

/-- Universal R-triviality of fibres is preserved by arbitrary base change. -/
theorem HasRTrivialFibers.baseChange (h : HasRTrivialFibers f) (hp : IsPullback g u p f) :
    HasRTrivialFibers g := by
  intro E _ a b he
  have e : (a ≫ u) ≫ f = (b ≫ u) ≫ f := by
    rw [Category.assoc, Category.assoc, ← hp.w, ← Category.assoc, he, Category.assoc]
  exact (h E _ _ e).pullback hp a b rfl rfl he

/-- Universal R-triviality composes if the first morphism admits a section.
Join both points to the section and lift the middle chain along it. -/
theorem HasRTrivialFibers.comp (h : HasRTrivialFibers f) {q : Y ⟶ B}
    (k : HasRTrivialFibers q) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 _) :
    HasRTrivialFibers (f ≫ q) := by
  intro E _ a b he
  have hr (v : Spec (.of E) ⟶ X) : REquivalent (f ≫ q) v ((v ≫ f) ≫ s) := by
    have e := h E v ((v ≫ f) ≫ s) (by rw [Category.assoc, hs, Category.comp_id])
    have e' := e.map (g := f ≫ q) (𝟙 X) q (Category.id_comp _)
    rwa [Category.comp_id, Category.comp_id] at e'
  rw [← Category.assoc, ← Category.assoc b] at he
  have e := (k E _ _ he).map (g := f ≫ q) s (𝟙 _)
    (by rw [← Category.assoc, hs, Category.id_comp, Category.comp_id])
  exact (hr a).trans (e.trans (hr b).symm)

end AlgebraicGeometry
