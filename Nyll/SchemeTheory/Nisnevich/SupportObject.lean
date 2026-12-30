/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.FreeYoneda
public import Nyll.SchemeTheory.Nisnevich.ExtBoundary
public import Mathlib.CategoryTheory.Sites.Abelian

/-! # A corepresentative for cohomology with supports

For a monomorphism `V ⟶ U` of test objects, the quotient of free
abelian sheaves corepresents sections on `U` vanishing on `V`. Taking
Ext from this quotient computes cohomology supported in the complement.
We use this presentation throughout, including for excision. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace CategoryTheory.Sheaf.Support

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u + 1}]

variable {U V W U' V' W' : C}

section

variable (J)

/-- The quotient of the free abelian sheaves of two test objects. -/
abbrev pair (f : V ⟶ U) := cokernel ((free J).map f)

/-- The universal section of the relative object. -/
abbrev quotient (f : V ⟶ U) : (free J).obj U ⟶ pair J f :=
  cokernel.π ((free J).map f)

/-- The morphism of relative objects induced by a commutative square. -/
def pairMap (f : V ⟶ U) (g : V' ⟶ U') (i : V ⟶ V') (j : U ⟶ U')
    (e : i ≫ g = f ≫ j) : pair J f ⟶ pair J g :=
  cokernel.map _ _ ((free J).map i) ((free J).map j)
    (by rw [← Functor.map_comp, ← Functor.map_comp, e])

theorem quotient_pairMap (f : V ⟶ U) (g : V' ⟶ U') (i : V ⟶ V') (j : U ⟶ U')
    (e : i ≫ g = f ≫ j) :
    quotient J f ≫ pairMap J f g i j e = (free J).map j ≫ quotient J g :=
  cokernel.π_desc _ _ _

theorem pairMap_comp {U'' V'' : C} (f : V ⟶ U) (g : V' ⟶ U') (h : V'' ⟶ U'')
    (i : V ⟶ V') (j : U ⟶ U') (k : V' ⟶ V'') (l : U' ⟶ U'')
    (e : i ≫ g = f ≫ j) (e' : k ≫ h = g ≫ l) :
    pairMap J f g i j e ≫ pairMap J g h k l e' =
      pairMap J f h (i ≫ k) (j ≫ l) (by rw [Category.assoc, e',
        ← Category.assoc, e, Category.assoc]) := by
  rw [← cancel_epi (quotient J f), ← Category.assoc, quotient_pairMap, Category.assoc,
    quotient_pairMap,
    quotient_pairMap, Functor.map_comp, Category.assoc]

theorem pairMap_id (f : V ⟶ U) :
    pairMap J f f (𝟙 V) (𝟙 U) (by rw [Category.id_comp, Category.comp_id]) = 𝟙 _ := by
  rw [← cancel_epi (quotient J f), quotient_pairMap, Functor.map_id,
    Category.id_comp, Category.comp_id]

/-- The complex of free sheaves and their quotient. -/
abbrev pairComplex (f : V ⟶ U) : ShortComplex (Sheaf J AddCommGrpCat.{u + 1}) :=
  ShortComplex.mk ((free J).map f) (quotient J f) (cokernel.condition _)

theorem pair_shortExact (f : V ⟶ U) [Mono f] : (pairComplex J f).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _
    (cokernelIsCokernel ((free J).map f)))
    (mono_free_map J f) (inferInstanceAs (Epi (quotient J f)))

/-- The functoriality of the relative complex. -/
def pairComplexMap (f : V ⟶ U) (g : V' ⟶ U') (i : V ⟶ V') (j : U ⟶ U')
    (e : i ≫ g = f ≫ j) : pairComplex J f ⟶ pairComplex J g :=
  ShortComplex.homMk ((free J).map i) ((free J).map j) (pairMap J f g i j e)
    (by change (free J).map i ≫ (free J).map g = (free J).map f ≫ (free J).map j
        rw [← Functor.map_comp, ← Functor.map_comp, e])
    (quotient_pairMap J f g i j e).symm

end

variable {F : Sheaf J AddCommGrpCat.{u + 1}}

/-- The section corresponding to a map from the relative quotient. -/
def supportedSection (f : V ⟶ U) (a : pair J f ⟶ F) :=
  sections U F (quotient J f ≫ a)

theorem supportedSection_vanishes (f : V ⟶ U) (a : pair J f ⟶ F) :
    F.obj.map f.op (supportedSection f a) = 0 := by
  rw [supportedSection, ← sections_map, ← Category.assoc,
    show (free J).map f ≫ quotient J f = 0 from cokernel.condition _,
    zero_comp, map_zero]

theorem supportedSection_injective (f : V ⟶ U) :
    Function.Injective (supportedSection (F := F) f) :=
  fun _ _ h => (cancel_epi (quotient J f)).mp ((sections U F).injective h)

theorem exists_supportedSection (f : V ⟶ U) (s : F.obj.obj (op U))
    (hs : F.obj.map f.op s = 0) : ∃ a : pair J f ⟶ F, supportedSection f a = s := by
  have h : (free J).map f ≫ (sections U F).symm s = 0 := by
    apply (sections V F).injective
    rw [sections_map, AddEquiv.apply_symm_apply, hs, map_zero]
  refine ⟨cokernel.desc _ _ h, ?_⟩
  rw [supportedSection, quotient, cokernel.π_desc, AddEquiv.apply_symm_apply]

theorem supportedSection_map (f : V ⟶ U) (g : V' ⟶ U') (i : V ⟶ V') (j : U ⟶ U')
    (e : i ≫ g = f ≫ j) (a : pair J g ⟶ F) :
    supportedSection f (pairMap J f g i j e ≫ a) = F.obj.map j.op (supportedSection g a) := by
  rw [supportedSection, ← Category.assoc, quotient_pairMap, Category.assoc,
    sections_map, supportedSection]

variable [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]

/-- Site cohomology of a test object with lifted coefficients. -/
abbrev cohomology (U : C) (F : Sheaf J AddCommGrpCat.{u + 1}) (n : ℕ) :=
  Ext.{u + 1} ((free J).obj U) F n

/-- Cohomology supported on the complement of `V ⟶ U`. -/
abbrev supported (f : V ⟶ U) (F : Sheaf J AddCommGrpCat.{u + 1}) (n : ℕ) :=
  Ext.{u + 1} (pair J f) F n

/-- Computation of ordinary sheaf cohomology from the terminal object. -/
def globalEquiv {T : C} (hT : IsTerminal T) (F : Sheaf J AddCommGrpCat.{u + 1}) (n : ℕ) :
    Sheaf.H.{u + 1} F n ≃+ cohomology T F n :=
  (((Abelian.extFunctor n).mapIso (terminalIso J hT).op).app F).addCommGroupIsoToAddEquiv

end CategoryTheory.Sheaf.Support
