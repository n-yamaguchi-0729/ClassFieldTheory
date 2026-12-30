/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.ClassFieldTheory
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianGeometricHom
public import Nyll.SchemeTheory.Cycles.Zero.DegreeZero

/-! # Naturality of degree-zero reciprocity under proper pushforward -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.IsClassFieldTheory

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {p : X ⟶ Spec (.of k)} [IsProper p] {x : Spec (.of Ω) ⟶ X}
    {q : Y ⟶ Spec (.of k)} [IsProper q] {y : Spec (.of L) ⟶ Y}
    (hp : IsClassFieldTheory p x) (hq : IsClassFieldTheory q y)
    (f : X ⟶ Y) [IsProper f] (h : f ≫ q = p)

local notation "eX" => Multiplicative.ofAdd.trans hp.degreeZeroEquiv.toEquiv
local notation "eY" => Multiplicative.ofAdd.trans hq.degreeZeroEquiv.toEquiv

/-- The degree-zero reciprocity isomorphisms identify proper pushforward with
the induced map on the geometric parts of the abelianized fundamental groups. -/
theorem degreeZeroEquiv_natural :
    abelianGeometricHom p x q y f h ∘ eX = eY ∘ ChowZero.pushZero p q f h := by
  funext a
  exact Subtype.ext (reciprocity_push p x q y f h a.val)

include hp hq

/-- Degree-zero classes push forward injectively exactly when the map on
the geometric parts of the abelianizations is injective. -/
theorem pushZero_injective_iff :
    Function.Injective (ChowZero.pushZero p q f h) ↔
      Function.Injective (abelianGeometricHom p x q y f h) := by
  rw [← Equiv.comp_injective (ChowZero.pushZero p q f h) eY,
    ← hp.degreeZeroEquiv_natural hq f h, Equiv.injective_comp]

/-- All degree-zero classes lift exactly when all geometric elements lift. -/
theorem pushZero_surjective_iff :
    Function.Surjective (ChowZero.pushZero p q f h) ↔
      Function.Surjective (abelianGeometricHom p x q y f h) := by
  rw [← Equiv.comp_surjective (ChowZero.pushZero p q f h) eY,
    ← hp.degreeZeroEquiv_natural hq f h, Equiv.surjective_comp]

/-- Proper pushforward is an isomorphism in degree zero if and only if the
induced map on the geometric parts of the abelianizations is an isomorphism. -/
theorem pushZero_bijective_iff :
    Function.Bijective (ChowZero.pushZero p q f h) ↔
      Function.Bijective (abelianGeometricHom p x q y f h) :=
  and_congr (hp.pushZero_injective_iff hq f h) (hp.pushZero_surjective_iff hq f h)

end HigherDimensionalClassFieldTheory.IsClassFieldTheory
