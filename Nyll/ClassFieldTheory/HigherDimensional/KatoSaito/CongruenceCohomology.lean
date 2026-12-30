/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.Classes
public import Nyll.SchemeTheory.Nisnevich.MilnorUnits

/-! # The cohomological group in dimension one

The ring-level map sending a one-symbol to its unit is natural. It
therefore compares both absolute and reduced coefficients and gives an
isomorphism of relative sheaves, functorial in the ideal. -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {I J L : X.IdealSheafData}

/-- The functor of units written additively. -/
abbrev unitsCoefficients : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ commGroupAddCommGroupEquivalence.functor

/-- Units whose reduction modulo the given closed subscheme is one. -/
abbrev congruenceUnits (I : X.IdealSheafData) := relative unitsCoefficients I

/-- The universal one-symbol identifies relative Milnor `K₁` with the
sheaf of congruence units. -/
def congruenceIso (I : X.IdealSheafData) : relativeMilnor I 1 ≅ congruenceUnits I :=
  relativeIso RingMilnor.unitsIso I

/-- In dimension one the class group is the first Nisnevich cohomology
group of the sheaf of congruence units. -/
def congruenceEquiv (I : X.IdealSheafData) :
    Classes I 1 ≃+ Sheaf.H (congruenceUnits I) 1 :=
  ((cohomology X 1).mapIso (congruenceIso I)).addCommGroupIsoToAddEquiv

theorem congruenceEquiv_transition (h : I ≤ J) (c : Classes I 1) :
    congruenceEquiv J (transition h 1 c) =
      Sheaf.H.map (relax unitsCoefficients h) 1 (congruenceEquiv I c) := by
  have he := (cohomology X 1).congr_map (relativeIso_relax RingMilnor.unitsIso h)
  rw [(cohomology X 1).map_comp, (cohomology X 1).map_comp] at he
  exact ConcreteCategory.congr_hom he.symm c

end HigherDimensionalClassFieldTheory.KatoSaito
