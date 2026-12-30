/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.OpenTest
public import Nyll.SchemeTheory.Nisnevich.Excision

/-! # Restricting and detecting supported classes

Restriction is defined by an actual pullback of test objects. Vanishing
is preserved under further restriction and detected after excision. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace CategoryTheory.Sheaf.Support

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]

theorem supportMap_comp_of_eq {U₁ U₂ U₃ V₁ V₂ V₃ : C}
    (f : V₁ ⟶ U₁) (g : V₂ ⟶ U₂) (h : V₃ ⟶ U₃)
    (i : V₁ ⟶ V₂) (j : U₁ ⟶ U₂) (e : i ≫ g = f ≫ j)
    (k : V₂ ⟶ V₃) (l : U₂ ⟶ U₃) (e' : k ≫ h = g ≫ l)
    (p : V₁ ⟶ V₃) (q : U₁ ⟶ U₃) (w : p ≫ h = f ≫ q) (hq : j ≫ l = q)
    {F : Sheaf J AddCommGrpCat.{u + 1}} {n : ℕ} (a : supported h F n) :
    supportMap F f g i j e n (supportMap F g h k l e' n a) =
      supportMap F f h p q w n a := by
  have he : pairMap J f g i j e ≫ pairMap J g h k l e' = pairMap J f h p q w := by
    rw [← cancel_epi (quotient J f), ← Category.assoc, quotient_pairMap,
      Category.assoc, quotient_pairMap, quotient_pairMap, ← Category.assoc,
      ← Functor.map_comp, hq]
  rw [supportMap, supportMap, pull_comp, he]

end CategoryTheory.Sheaf.Support

open CategoryTheory.Sheaf.Support

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V W : X.Etale}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {T : X.Etale} {n : ℕ}

/-- Restrict to a test object and pull back the support. -/
abbrev resSupport (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (f : V ⟶ U) (j : T ⟶ U) (n : ℕ) :
    supported f F n →+ supported (pullback.snd f j) F n :=
  supportMap F _ _ (pullback.fst f j) j pullback.condition n

theorem res_zero_of_range_subset (j : V ⟶ U) [IsOpenImmersion j.left] (k : W ⟶ U)
    (h : Set.range k.left ⊆ Set.range j.left) (a : cohomology U F n)
    (ha : res F j n a = 0) : res F k n a = 0 := by
  rw [← openFactor_comp j k h, ← res_comp, ha, map_zero]

theorem resSupport_zero_comp (f : V ⟶ U) (j : T ⟶ U) (k : W ⟶ T) (a : supported f F n)
    (ha : resSupport F (pullback.snd f j) k n (resSupport F f j n a) = 0) :
    resSupport F f (k ≫ j) n a = 0 := by
  let g := pullback.snd f j
  let h := pullback.snd f (k ≫ j)
  let r := pullback.fst f (k ≫ j)
  have he : r ≫ f = (h ≫ k) ≫ j := pullback.condition.trans (Category.assoc _ _ _).symm
  let i := pullback.lift r (h ≫ k) he
  have hi : i ≫ g = h ≫ k := pullback.lift_snd _ _ _
  let q := pullback.lift i h hi
  have hq : q ≫ pullback.snd g k = h ≫ 𝟙 W :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm
  have h₁ := supportMap_comp_of_eq h (pullback.snd g k) g q (𝟙 W) hq
    (pullback.fst g k) k pullback.condition i k hi (Category.id_comp _) (resSupport F f j n a)
  have h₂ := supportMap_comp_of_eq h g f i k hi (pullback.fst f j) j pullback.condition
    r (k ≫ j) pullback.condition rfl a
  exact (h₁.trans h₂).symm.trans ((congrArg (supportMap F h _ q (𝟙 W) hq n) ha).trans
    (map_zero _))

theorem resSupport_zero_of_comp (f : V ⟶ U) [IsOpenImmersion f.left]
    (j : T ⟶ U) (k : W ⟶ T)
    (hk : UniqueFieldLifts k.left (Set.range (pullback.snd f j).left)ᶜ) (a : supported f F n)
    (ha : resSupport F f (k ≫ j) n a = 0) : resSupport F f j n a = 0 := by
  let g := pullback.snd f j
  let h := pullback.snd f (k ≫ j)
  let r := pullback.fst f (k ≫ j)
  have he : r ≫ f = (h ≫ k) ≫ j := pullback.condition.trans (Category.assoc _ _ _).symm
  let i := pullback.lift r (h ≫ k) he
  have hi : i ≫ g = h ≫ k := pullback.lift_snd _ _ _
  have : IsOpenImmersion g.left := open_pullback_snd f j
  have : IsOpenImmersion h.left := open_pullback_snd f (k ≫ j)
  have hp (w : W.left) (hw : k.left w ∈ Set.range g.left) : w ∈ Set.range h.left :=
    (mem_range_pullback_snd f (k ≫ j) w).mpr ((mem_range_pullback_snd f j _).mp hw)
  apply (supportMap_bijective_of_excision g h i k hi hp hk F n).injective
  rw [map_zero]
  exact (supportMap_comp_of_eq h g f i k hi (pullback.fst f j) j pullback.condition
    r (k ≫ j) pullback.condition rfl a).trans ha

theorem resSupport_zero_of_excision (f : V ⟶ U) [IsOpenImmersion f.left]
    (j : T ⟶ U) (k : W ⟶ U)
    (hk : UniqueFieldLifts k.left (Set.range j.left ∩ (Set.range f.left)ᶜ))
    (a : supported f F n) (ha : resSupport F f k n a = 0) : resSupport F f j n a = 0 := by
  apply resSupport_zero_of_comp f j (pullback.snd k j) _ a
  · rw [← pullback.condition]
    apply resSupport_zero_comp
    rw [ha, map_zero]
  · apply uniqueFieldLifts_pullback
    apply hk.mono
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨_, rfl⟩, fun h => ht ((mem_range_pullback_snd f j t).mpr h)⟩

end AlgebraicGeometry.Scheme.Nisnevich
