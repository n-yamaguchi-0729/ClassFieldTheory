/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeClassification
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Relative tame class field theory over a finite field -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X R : Scheme.{u}} [ConnectedSpace X]
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsSeparated p] [QuasiCompact p]
    (g : X ⟶ R) (z : Spec (.of Ω) ⟶ X)

/-- Kerz–Schmidt 8.12 over a finite field. The relative local condition
uses precisely the places with a centre on the base curve. The norm
quotient applies also to a connected non-Galois cover and is identified
by reciprocity with the deck group of its maximal abelian subcover. -/
theorem relative_geometric_reciprocity
    (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d]
    (hg : g ≫ d = p) (hs : ∃ V : X.Opens, Nonempty V.toScheme ∧ Smooth (V.ι ≫ g)) :
    let _ : IsIntegral X := isIntegral_of_smooth_of_preconnectedSpace p
    RelativeSequence p g z ∧ RelativeCorrespondence p g z ∧
    (∀ W : FiniteEtale X, ConnectedSpace W.left → RelativeTameCover p g W →
      ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
        RelativeTameCover p g V ∧ Nonempty (W ⟶ V) ∧ relativeNorm p g V = relativeNorm p g W ∧
        (∀ (T : FiniteEtale X) [IsGalois T] [IsMulCommutative (Aut T)],
          Nonempty (W ⟶ T) ↔ Nonempty (V ⟶ T)) ∧
        RelativePointedQuotient z (relativeNorm p g W) V) ∧
    (∀ N : AddSubgroup (RelativeClasses p g),
      (∃ W : FiniteEtale X, ConnectedSpace W.left ∧ RelativeTameCover p g W ∧
        relativeNorm p g W = N) ↔
          IsOpen (N : Set (RelativeClasses p g)) ∧ Finite (RelativeClasses p g ⧸ N)) ∧
    (∀ N : AddSubgroup (RelativeClasses p g), IsOpen (N : Set (RelativeClasses p g)) →
      (Finite (RelativeClasses p g ⧸ N) ↔ N.map (relativeDegree p g) ≠ ⊥)) := by
  have := isIntegral_of_smooth_of_preconnectedSpace p
  obtain ⟨he, hc⟩ := relative_sequence p g z d hg hs
  exact ⟨he, hc, fun W _ ht => ht.maximal_subcover z, hc.norm_iff, hc.finite_quotient_iff⟩

end HigherDimensionalClassFieldTheory.Wiesend
