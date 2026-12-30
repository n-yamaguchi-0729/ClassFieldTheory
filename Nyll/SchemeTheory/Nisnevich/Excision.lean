/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.ZeroExtension
public import Nyll.SchemeTheory.Nisnevich.SupportSequence
public import Nyll.SchemeTheory.Nisnevich.Cohomology

/-! # Nisnevich excision with supports

An étale morphism with unique lifts of field-valued points above the
complement of an open immersion induces an isomorphism on relative
objects, hence on supported cohomology in every degree. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V W : X.Etale}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {T : X.Etale}

variable (f : V ⟶ U) (g : W ⟶ T) [IsOpenImmersion f.left] [IsOpenImmersion g.left]
    (i : W ⟶ V) (j : T ⟶ U) (e : i ≫ f = g ≫ j)

theorem isIso_pairMap_of_excision
    (hp : ∀ t : T.left, j.left t ∈ Set.range f.left → t ∈ Set.range g.left)
    (hj : UniqueFieldLifts j.left (Set.range f.left)ᶜ) :
    IsIso (pairMap X.smallNisnevichTopology g f i j e) := by
  apply isIso_of_coyoneda_map_bijective
  intro F
  apply (Function.bijective_iff_existsUnique _).mpr
  intro a
  have ha : ∀ t : T.left, j.left t ∈ Set.range f.left →
      AgreeAtPoint F t (supportedSection g a) 0 := by
    intro t ht
    apply agreeAtPoint_of_map_eq g (hp t ht)
    rw [supportedSection_vanishes, map_zero]
  obtain ⟨b, ⟨hb, hb'⟩, hu⟩ := existsUnique_zeroExtension f j hj (supportedSection g a) ha
  obtain ⟨q, hq⟩ := exists_supportedSection f b hb
  refine ⟨q, ?_, fun q' hq' => ?_⟩
  · apply supportedSection_injective g
    rw [supportedSection_map, hq, hb']
  · apply supportedSection_injective f
    rw [hq]
    apply hu
    exact ⟨supportedSection_vanishes f q', (supportedSection_map g f i j e q').symm.trans
      (congrArg (supportedSection g) hq')⟩

/-- Nisnevich excision for an arbitrary abelian sheaf. -/
theorem supportMap_bijective_of_excision
    (hp : ∀ t : T.left, j.left t ∈ Set.range f.left → t ∈ Set.range g.left)
    (hj : UniqueFieldLifts j.left (Set.range f.left)ᶜ)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    Function.Bijective (supportMap F g f i j e n) := by
  have := isIso_pairMap_of_excision f g i j e hp hj
  exact pull_bijective _ F n

end AlgebraicGeometry.Scheme.Nisnevich
