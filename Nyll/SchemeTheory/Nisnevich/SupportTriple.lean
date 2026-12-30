/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SupportObject

import StacksFrontier.CategoryTheory.Sites.Modules.AdicQuotientModuleTower

/-! # The long exact sequence for nested supports

For `W ⟶ V ⟶ U` monomorphisms, the third isomorphism theorem for
free abelian sheaves realizes the maps of cohomology with supports
as the Ext sequence of a short exact sequence of quotients. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace CategoryTheory.Sheaf.Support

private theorem quotient_shortExact {D : Type*} [Category* D] [Abelian D]
    {A B C : D} (i : A ⟶ B) (j : B ⟶ C) (k : A ⟶ C) [Mono i] [Mono j]
    (h : i ≫ j = k) (l : cokernel i ⟶ cokernel k) (r : cokernel k ⟶ cokernel j)
    (hl : cokernel.π i ≫ l = j ≫ cokernel.π k)
    (hr : cokernel.π k ≫ r = cokernel.π j) (w : l ≫ r = 0) :
    (ShortComplex.mk l r w).ShortExact := by
  subst k
  have h₁ : l = Stacks.Abelian.cokernelCompι i j := by
    rw [← cancel_epi (cokernel.π i), hl, Stacks.Abelian.π_comp_cokernelCompι]
  have h₂ : r = Stacks.Abelian.cokernelCompπ i j := by
    rw [← cancel_epi (cokernel.π (i ≫ j)), hr, Stacks.Abelian.π_comp_cokernelCompπ]
  subst l r
  exact Stacks.Abelian.cokernelCompShortComplex_shortExact i j

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u + 1}]

variable (J) {U V W : C} (f : W ⟶ V) (g : V ⟶ U) (h : W ⟶ U) (e : f ≫ g = h)

/-- The first arrow on quotients yields restriction of supported classes. -/
abbrev tripleIn (e : f ≫ g = h) : pair J f ⟶ pair J h :=
  pairMap J f h (𝟙 W) g (by rw [Category.id_comp, e])

/-- The second arrow on quotients yields enlargement of support. -/
abbrev tripleOut (e : f ≫ g = h) : pair J h ⟶ pair J g :=
  pairMap J h g f (𝟙 U) (by rw [Category.comp_id, e])

theorem quotient_tripleIn (e : f ≫ g = h) :
    quotient J f ≫ tripleIn J f g h e = (free J).map g ≫ quotient J h :=
  quotient_pairMap _ _ _ _ _ _

theorem quotient_tripleOut (e : f ≫ g = h) :
    quotient J h ≫ tripleOut J f g h e = quotient J g := by
  rw [tripleOut, quotient_pairMap, Functor.map_id, Category.id_comp]

theorem triple_zero (e : f ≫ g = h) :
    tripleIn J f g h e ≫ tripleOut J f g h e = 0 := by
  rw [← cancel_epi (quotient J f), ← Category.assoc, quotient_tripleIn,
    Category.assoc, quotient_tripleOut, comp_zero]
  exact cokernel.condition _

/-- The short complex of a triple of nested objects. -/
abbrev tripleComplex (e : f ≫ g = h) : ShortComplex (Sheaf J AddCommGrpCat.{u + 1}) :=
  ShortComplex.mk _ _ (triple_zero J f g h e)

theorem triple_shortExact [Mono f] [Mono g] (e : f ≫ g = h) :
    (tripleComplex J f g h e).ShortExact := by
  have := mono_free_map J f
  have := mono_free_map J g
  exact quotient_shortExact ((free J).map f) ((free J).map g) ((free J).map h)
    (by rw [← Functor.map_comp, e]) _ _ (quotient_tripleIn J f g h e)
    (quotient_tripleOut J f g h e) (triple_zero J f g h e)

end CategoryTheory.Sheaf.Support
