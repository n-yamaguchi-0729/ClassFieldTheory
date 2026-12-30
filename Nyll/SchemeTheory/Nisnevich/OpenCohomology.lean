/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SupportRestriction

/-! # Nisnevich cohomology on opens and pairs of opens

We work in the fixed ambient site. Inclusions of opens in the base
give explicit maps of test objects, and order proofs record inclusions
of supports without transporting across iterated open subschemes. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {A B C U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

/-- The object of the small site represented by an open subscheme. -/
abbrev testObj (U : X.Opens) : X.Etale := Scheme.Etale.mk U.ι

/-- An inclusion of opens as a morphism on the small site. -/
def testMap (h : U ≤ V) : testObj U ⟶ testObj V :=
  MorphismProperty.Over.homMk (X.homOfLE h) (X.homOfLE_ι h)

instance testMap_isOpenImmersion (h : U ≤ V) : IsOpenImmersion (testMap h).left :=
  inferInstanceAs (IsOpenImmersion (X.homOfLE h))

instance testMap_mono (h : U ≤ V) : Mono (testMap h) := mono_of_open _

theorem testMap_comp (h : U ≤ V) (k : V ≤ W) :
    testMap h ≫ testMap k = testMap (h.trans k) :=
  MorphismProperty.Over.Hom.ext (X.homOfLE_homOfLE h k)

theorem testMap_id (U : X.Opens) : testMap (le_refl U) = 𝟙 _ :=
  MorphismProperty.Over.Hom.ext (X.homOfLE_rfl U)

theorem mem_range_testMap (h : U ≤ V) (x : (testObj V).left) :
    x ∈ Set.range (testMap h).left ↔ V.ι x ∈ U := by
  change x ∈ (X.homOfLE h).opensRange ↔ _
  rw [X.opensRange_homOfLE]
  rfl

theorem testMap_ι_apply (h : U ≤ V) (x : (testObj U).left) :
    V.ι ((testMap h).left x) = U.ι x :=
  congrArg (fun f : U.toScheme ⟶ X => f x) (X.homOfLE_ι h)

/-- The whole scheme as the terminal object of its small site. -/
def terminal_open (X : Scheme.{u}) : IsTerminal (testObj (⊤ : X.Opens)) := by
  let V := (⊤ : X.Opens)
  have h (T : X.Etale) : Set.range T.hom ⊆ Set.range V.ι := by
    rw [Opens.range_ι]
    exact Set.subset_univ _
  let i (T : X.Etale) : T ⟶ testObj V :=
    MorphismProperty.Over.homMk (IsOpenImmersion.lift V.ι T.hom (h T))
      (IsOpenImmersion.lift_fac _ _ _)
  refine IsTerminal.ofUniqueHom i (fun T m => MorphismProperty.Over.Hom.ext ?_)
  apply (cancel_mono V.ι).mp
  exact (MorphismProperty.Over.w m).trans (MorphismProperty.Over.w (i T)).symm

section

variable (F)

/-- Nisnevich cohomology of an open subscheme evaluated in the ambient site. -/
abbrev OpenH (U : X.Opens) (n : ℕ) := cohomology (testObj U) F n

/-- Nisnevich cohomology of `U` with support in `U ∖ A`. -/
abbrev RelH (h : A ≤ U) (n : ℕ) := supported (testMap h) F n

/-- The terminal-object identification with global cohomology. -/
def openTopEquiv (n : ℕ) : OpenH F ⊤ n ≃+ Sheaf.H.{u + 1} F n :=
  (globalEquiv (terminal_open X) F n).symm

/-- Restriction to a smaller open. -/
abbrev openRes (h : U ≤ V) (n : ℕ) : OpenH F V n →+ OpenH F U n := res F (testMap h) n

/-- Restriction to a subpair, including extension of supports. -/
abbrev relRes (h : A ≤ U) (k : B ≤ V) (i : A ≤ B) (j : U ≤ V) (n : ℕ) :
    RelH F k n →+ RelH F h n :=
  supportMap F (testMap h) (testMap k) (testMap i) (testMap j)
    (by rw [testMap_comp, testMap_comp]) n

/-- Forget the support. -/
abbrev relForget (h : A ≤ U) (n : ℕ) : RelH F h n →+ OpenH F U n :=
  forgetSupport F (testMap h) n

/-- The boundary into the complement of an open. -/
abbrev relBoundary (h : A ≤ U) (n : ℕ) : OpenH F A n →+ RelH F h (n + 1) :=
  connecting F (testMap h) n

end

theorem openRes_comp (h : U ≤ V) (k : V ≤ W) (a : OpenH F W n) :
    openRes F h n (openRes F k n a) = openRes F (h.trans k) n a := by
  rw [openRes, openRes, res_comp, testMap_comp]

theorem openRes_id (a : OpenH F U n) : openRes F (le_refl U) n a = a := by
  rw [openRes, testMap_id, res_id]

theorem relRes_comp (h : A ≤ U) (k : B ≤ V) (l : C ≤ W)
    (i : A ≤ B) (j : U ≤ V) (p : B ≤ C) (q : V ≤ W) (a : RelH F l n) :
    relRes F h k i j n (relRes F k l p q n a) = relRes F h l (i.trans p) (j.trans q) n a :=
  supportMap_comp_of_eq _ _ _ _ _ _ _ _ _ _ _ _ (testMap_comp j q) a

theorem relRes_id (h : A ≤ U) (a : RelH F h n) :
    relRes F h h le_rfl le_rfl n a = a := by
  simp only [relRes, supportMap, testMap_id, pairMap_id, pull_id]

end AlgebraicGeometry.Scheme.Nisnevich
