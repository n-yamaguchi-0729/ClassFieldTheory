/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.HenselianEvaluation
public import Nyll.SchemeTheory.Nisnevich.OpenSequence
public import Nyll.SchemeTheory.Nisnevich.OpenCoefficients

/-! # Cohomology supported in a henselian local scheme

In positive degree the localization boundary identifies cohomology of
an open with cohomology one degree higher supported in its complement.
In degree zero it is still surjective. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {A U : X.Opens} {R : Type u} [CommRing R] [HenselianLocalRing R]
    (e : Spec (.of R) ≅ U.toScheme)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (h : A ≤ U) (n : ℕ)

include e in
theorem relBoundary_surjective_of_henselian :
    Function.Surjective (relBoundary F h n) := by
  intro a
  exact (relForget_eq_zero_iff h a).mp (cohomology_eq_zero_of_henselian
    (U := testObj U) e (relForget F h (n + 1) a))

include e in
theorem relBoundary_bijective_of_henselian :
    Function.Bijective (relBoundary F h (n + 1)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, relBoundary_surjective_of_henselian e F h _⟩
  intro a ha
  obtain ⟨b, rfl⟩ := (relBoundary_eq_zero_iff h a).mp ha
  rw [cohomology_eq_zero_of_henselian (U := testObj U) e b, map_zero]

include e in
/-- The localization isomorphism for the complement of an open in
a henselian local test object. -/
def henselianBoundaryEquiv : OpenH F A (n + 1) ≃+ RelH F h (n + 2) :=
  AddEquiv.ofBijective (relBoundary F h (n + 1)) (relBoundary_bijective_of_henselian e F h n)

theorem henselianBoundaryEquiv_apply (a : OpenH F A (n + 1)) :
    henselianBoundaryEquiv e F h n a = relBoundary F h (n + 1) a := rfl

variable {F} {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

theorem henselianBoundaryEquiv_natural (t : F ⟶ G) (a : OpenH F A (n + 1)) :
    relMap t h (n + 2) (henselianBoundaryEquiv e F h n a) =
      henselianBoundaryEquiv e G h n (openMap t A (n + 1) a) :=
  relMap_relBoundary t h a

end AlgebraicGeometry.Scheme.Nisnevich
