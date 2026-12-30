/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Projective
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.DegreeZeroFunctoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianBijective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConnectedPullbacks
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import Nyll.SchemeTheory.Cycles.Zero.PushComparison

/-! # Testing proper pushforward by maps on abelianized fundamental groups -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

attribute [local instance] geometricallyConnected_of_geometricallyIrreducible

variable {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] [GeometricallyIntegral p]
    (hp : IsProjectiveMorphism p)
    (q : Y ⟶ Spec (.of k)) [IsProper q] [Smooth q] [GeometricallyIntegral q]
    (hq : IsProjectiveMorphism q) (f : X ⟶ Y) [IsProper f] (h : f ≫ q = p)

include hp hq

section

variable {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of L) ⟶ Y)

/-- Over a finite field the map on abelianized fundamental groups detects
injectivity of proper pushforward on degree-zero Chow groups. -/
theorem pushZero_injective_iff_abelianFundamentalGroupHom :
    Function.Injective (ChowZero.pushZero p q f h) ↔
      Function.Injective (abelianFundamentalGroupHom x f y) :=
  ((isClassFieldTheory p hp x).pushZero_injective_iff (isClassFieldTheory q hq y) f h).trans
    (abelianGeometricHom_injective_iff p x q y f h)

/-- The map on abelianized fundamental groups also detects surjectivity
of proper pushforward on degree-zero Chow groups. -/
theorem pushZero_surjective_iff_abelianFundamentalGroupHom :
    Function.Surjective (ChowZero.pushZero p q f h) ↔
      Function.Surjective (abelianFundamentalGroupHom x f y) :=
  ((isClassFieldTheory p hp x).pushZero_surjective_iff (isClassFieldTheory q hq y) f h).trans
    (abelianGeometricHom_surjective_iff p x q y f h)

/-- The pushforward is an isomorphism in degree zero if and only if
the morphism induces an isomorphism on abelianized fundamental groups. -/
theorem pushZero_bijective_iff_abelianFundamentalGroupHom :
    Function.Bijective (ChowZero.pushZero p q f h) ↔
      Function.Bijective (abelianFundamentalGroupHom x f y) :=
  ((isClassFieldTheory p hp x).pushZero_bijective_iff (isClassFieldTheory q hq y) f h).trans
    (abelianGeometricHom_bijective_iff p x q y f h)

end

/-- If every connected finite étale cover stays connected on pullback,
then pushforward is surjective on classes of degree zero. -/
theorem pushZero_surjective_of_connected_pullbacks
    (hc : ∀ {V : Scheme.{u}} (g : V ⟶ Y) [IsFinite g] [Etale g] [ConnectedSpace V],
      ConnectedSpace ↑(Limits.pullback f g)) :
    Function.Surjective (ChowZero.pushZero p q f h) := by
  let x := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  let y := Y.genericExtensionMorphism (AlgebraicClosure Y.functionField)
  exact (pushZero_surjective_iff_abelianFundamentalGroupHom p hp q hq f h x y).mpr
    (abelianFundamentalGroupHom_surjective_of_connected_pullbacks f hc x y)

/-- An equivalence on finite étale covers gives an isomorphism in degree zero. -/
theorem pushZero_bijective_of_pullback_isEquivalence [(FiniteEtale.pullback f).IsEquivalence] :
    Function.Bijective (ChowZero.pushZero p q f h) := by
  let x := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  let y := Y.genericExtensionMorphism (AlgebraicClosure Y.functionField)
  exact (pushZero_bijective_iff_abelianFundamentalGroupHom p hp q hq f h x y).mpr
    (abelianFundamentalGroupHom_bijective_of_bijective x f y
      (fundamentalGroupHom_bijective_of_pullback_isEquivalence f x))

/-- The same equivalence on covers implies bijectivity on all Chow classes
because the source has cycles of every integral degree. -/
theorem push_bijective_of_pullback_isEquivalence [(FiniteEtale.pullback f).IsEquivalence] :
    Function.Bijective (ChowZero.push p q f h) := by
  let x := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  exact (ChowZero.push_bijective_iff_pushZero p q f h
    (isClassFieldTheory p hp x).surjective_degree).mpr
      (pushZero_bijective_of_pullback_isEquivalence p hp q hq f h)

end HigherDimensionalClassFieldTheory
