/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.Relative
public import Nyll.SchemeTheory.Nisnevich.MilnorFunctor

/-! # The cohomological class groups at finite modulus

We use the classical Milnor symbol sheaf. On a noetherian compactification
every quasi-coherent ideal is coherent. The dimension is a parameter, so
that the transition maps are defined on the same coefficient degree.
See Kerz, *Higher class field theory and the connected component*, §10. -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {I J L : X.IdealSheafData}

/-- The relative Milnor sheaf on the small Nisnevich site. -/
abbrev relativeMilnor (I : X.IdealSheafData) (d : ℕ) :=
  relative (RingMilnor.symbolsFunctor d) I

/-- The Nisnevich cohomology functor in a fixed degree. -/
def cohomology (X : Scheme.{u}) (d : ℕ) :
    Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1} :=
  Sheaf.functorH _ d

/-- For an arithmetic scheme of dimension `d`, the Kato–Saito group
at the ideal `I` is the degree-`d` Nisnevich cohomology of the relative
Milnor sheaf in degree `d`. -/
def Classes (I : X.IdealSheafData) (d : ℕ) : Type (u + 1) :=
  (cohomology X d).obj (relativeMilnor I d)

instance (I : X.IdealSheafData) (d : ℕ) : AddCommGroup (Classes I d) :=
  inferInstanceAs (AddCommGroup ((cohomology X d).obj (relativeMilnor I d)))

instance (I : X.IdealSheafData) (d : ℕ) : TopologicalSpace (Classes I d) := ⊥

instance (I : X.IdealSheafData) (d : ℕ) : DiscreteTopology (Classes I d) := ⟨rfl⟩

/-- Change the ideal, keeping the dimension fixed. The direction of
the map is from the thicker to the thinner closed subscheme. -/
def transition (h : I ≤ J) (d : ℕ) : Classes I d →+ Classes J d :=
  ((cohomology X d).map (relax (RingMilnor.symbolsFunctor d) h)).hom

theorem transition_id (I : X.IdealSheafData) (d : ℕ) :
    transition (le_refl I) d = AddMonoidHom.id _ := by
  unfold transition
  rw [relax_id, (cohomology X d).map_id]
  rfl

theorem transition_comp (h : I ≤ J) (g : J ≤ L) (d : ℕ) :
    transition (h.trans g) d = (transition g d).comp (transition h d) := by
  unfold transition
  rw [relax_comp, (cohomology X d).map_comp]
  rfl

end HigherDimensionalClassFieldTheory.KatoSaito
