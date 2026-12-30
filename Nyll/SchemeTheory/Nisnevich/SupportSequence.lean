/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SupportTriple

/-! # Localization and its functoriality in the test object -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace CategoryTheory.Sheaf.Support

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]
    {U V W U' V' : C} (F : Sheaf J AddCommGrpCat.{u + 1})

/-- Restrict a class to a test object. -/
abbrev res (f : V ⟶ U) (n : ℕ) : cohomology U F n →+ cohomology V F n :=
  pull ((free J).map f) F n

/-- Forget the support of a class. -/
abbrev forgetSupport (f : V ⟶ U) (n : ℕ) : supported f F n →+ cohomology U F n :=
  pull (quotient J f) F n

/-- Pull back on cohomology with supports. -/
abbrev supportMap (f : V ⟶ U) (g : V' ⟶ U') (i : V ⟶ V') (j : U ⟶ U')
    (e : i ≫ g = f ≫ j) (n : ℕ) : supported g F n →+ supported f F n :=
  pull (pairMap J f g i j e) F n

/-- The connecting map at `V ⟶ U`. -/
abbrev connecting (f : V ⟶ U) [Mono f] (n : ℕ) :
    cohomology V F n →+ supported f F (n + 1) :=
  boundary (pair_shortExact J f) F n

variable {F} {n : ℕ}

theorem res_id (x : cohomology U F n) : res F (𝟙 U) n x = x := by
  rw [res, Functor.map_id, pull_id]

theorem res_comp (f : W ⟶ V) (g : V ⟶ U) (x : cohomology U F n) :
    res F f n (res F g n x) = res F (f ≫ g) n x := by
  rw [res, res, pull_comp, ← Functor.map_comp]

theorem forgetSupport_map (f : V ⟶ U) (g : V' ⟶ U') (i : V ⟶ V') (j : U ⟶ U')
    (e : i ≫ g = f ≫ j) (x : supported g F n) :
    forgetSupport F f n (supportMap F f g i j e n x) = res F j n (forgetSupport F g n x) := by
  simp only [supportMap, forgetSupport, res, pull_comp, quotient_pairMap]

theorem connecting_map (f : V ⟶ U) (g : V' ⟶ U') [Mono f] [Mono g] (i : V ⟶ V')
    (j : U ⟶ U') (e : i ≫ g = f ≫ j) (x : cohomology V' F n) :
    connecting F f n (res F i n x) = supportMap F f g i j e (n + 1) (connecting F g n x) :=
  boundary_natural (pair_shortExact J f) (pair_shortExact J g) (pairComplexMap J f g i j e) x

theorem res_eq_zero_iff (f : V ⟶ U) [Mono f] (x : cohomology U F n) :
    res F f n x = 0 ↔ ∃ y, forgetSupport F f n y = x :=
  pull_eq_zero_iff (pair_shortExact J f) x

theorem connecting_eq_zero_iff (f : V ⟶ U) [Mono f] (x : cohomology V F n) :
    connecting F f n x = 0 ↔ ∃ y, res F f n y = x :=
  boundary_eq_zero_iff (pair_shortExact J f) x

theorem forgetSupport_eq_zero_iff (f : V ⟶ U) [Mono f] (x : supported f F (n + 1)) :
    forgetSupport F f (n + 1) x = 0 ↔ ∃ y, connecting F f n y = x :=
  pull_succ_eq_zero_iff (pair_shortExact J f) x

theorem restrict_support_eq_zero_iff (f : W ⟶ V) (g : V ⟶ U) (h : W ⟶ U)
    [Mono f] [Mono g] (e : f ≫ g = h) (x : supported h F n) :
    supportMap F f h (𝟙 W) g (by rw [Category.id_comp, e]) n x = 0 ↔
      ∃ y, supportMap F h g f (𝟙 U) (by rw [Category.comp_id, e]) n y = x :=
  pull_eq_zero_iff (triple_shortExact J f g h e) x

end CategoryTheory.Sheaf.Support
