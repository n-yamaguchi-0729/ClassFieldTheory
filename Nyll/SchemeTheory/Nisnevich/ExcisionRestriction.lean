/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SupportRestriction

/-! # Testing for zero on a restricted pair

A restriction that uses an explicit pair and one using a categorical
pullback have the same vanishing criterion when the second open is
the inverse image of the first. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V T W : X.Etale}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}
    (g : W ⟶ T) (f : V ⟶ U) (i : W ⟶ V) (j : T ⟶ U) (e : i ≫ f = g ≫ j)

theorem supportMap_zero_of_resSupport (a : supported f F n)
    (ha : resSupport F f j n a = 0) : supportMap F g f i j e n a = 0 := by
  let p := pullback.lift i g e
  have hp : p ≫ pullback.snd f j = g ≫ 𝟙 T := by
    rw [Category.comp_id]
    exact pullback.lift_snd i g e
  have he := supportMap_comp_of_eq g (pullback.snd f j) f p (𝟙 T) hp
    (pullback.fst f j) j pullback.condition i j e (Category.id_comp j) a
  exact he.symm.trans ((congrArg (supportMap F g (pullback.snd f j) p (𝟙 T) hp n) ha).trans
    (map_zero _))

theorem resSupport_zero_of_supportMap [IsOpenImmersion f.left] [IsOpenImmersion g.left]
    (h : ∀ t : T.left, j.left t ∈ Set.range f.left → t ∈ Set.range g.left)
    (a : supported f F n) (ha : supportMap F g f i j e n a = 0) : resSupport F f j n a = 0 := by
  have hs : Set.range (pullback.snd f j).left ⊆ Set.range g.left :=
    fun t ht => h t ((mem_range_pullback_snd f j t).mp ht)
  let p := openFactor g (pullback.snd f j) hs
  have hp : p ≫ g = pullback.snd f j ≫ 𝟙 T :=
    (openFactor_comp g _ hs).trans (Category.comp_id _).symm
  have he := supportMap_comp_of_eq (pullback.snd f j) g f p (𝟙 T) hp i j e
    (pullback.fst f j) j pullback.condition (Category.id_comp j) a
  exact he.symm.trans ((congrArg (supportMap F (pullback.snd f j) g p (𝟙 T) hp n) ha).trans
    (map_zero _))

end AlgebraicGeometry.Scheme.Nisnevich
