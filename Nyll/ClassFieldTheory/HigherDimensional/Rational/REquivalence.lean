/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Transfer
public import Nyll.AlgebraicCurves.Models.ZeroCycles.REquivalence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.REquivalence

/-! # Class field theory along morphisms with R-trivial fibres -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {p : X ⟶ Spec (.of k)} [IsProper p] {z : Spec (.of Ω) ⟶ X}
    {q : Y ⟶ Spec (.of k)} [IsProper q] {w : Spec (.of L) ⟶ Y}

/-- Class field theory ascends along proper retractions with universally
R-trivial fibres. The source is only required to be normal integral. -/
theorem IsClassFieldTheory.of_rTrivialFibers [IsNormalIntegral X]
    (h : IsClassFieldTheory q w) (f : X ⟶ Y) [IsProper f] (hf : f ≫ q = p)
    (hr : HasRTrivialFibers f) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 _) :
    IsClassFieldTheory p z :=
  h.of_push_bijective f hf (hr.push_bijective p q hf s hs)
    (hr.abelianFundamentalGroupHom_bijective z w s hs).1

/-- Class field theory descends along the same retractions. -/
theorem IsClassFieldTheory.to_rTrivialFibers [IsNormalIntegral X]
    (h : IsClassFieldTheory p z) (f : X ⟶ Y) [IsProper f] (hf : f ≫ q = p)
    (hr : HasRTrivialFibers f) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 _) :
    IsClassFieldTheory q w :=
  h.of_push_surjective f hf (hr.push_bijective p q hf s hs).2
    (hr.abelianFundamentalGroupHom_bijective z w s hs)

end HigherDimensionalClassFieldTheory
