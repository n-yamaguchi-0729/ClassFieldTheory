/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ProperFamily
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Geometric class field theory under the proper fibration hypothesis -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X Z D : Scheme.{u}} [ConnectedSpace X]
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsSeparated p] [QuasiCompact p]
    (z : Spec (.of Ω) ⟶ X)

/-- Kerz–Schmidt, Theorem 8.2. This includes the exact sequence with
component kernel, the topological isomorphism in degree zero, the
reciprocity isomorphism with the Galois group of the maximal abelian
subcover, the characterization of norms and the index criterion.
A nonempty smooth open in the total space suffices. -/
theorem geometric_reciprocity (j : D ⟶ X) [Etale j]
    (c : Z ⟶ Spec (.of k)) [IsCurve k c] [Smooth c] (f : D ⟶ Z) [IsProper f]
    (hj : f ≫ c = j ≫ p) (hs : ∃ V : D.Opens, Nonempty V.toScheme ∧ Smooth (V.ι ≫ f)) :
    let _ : IsIntegral X := isIntegral_of_smooth_of_preconnectedSpace p
    ComponentSequence p z ∧ OpenCorrespondence p z ∧
    (∀ W : FiniteEtale X, ConnectedSpace W.left →
      ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
        Nonempty (W ⟶ V) ∧ normSubgroup p V = normSubgroup p W ∧
        (∀ (T : FiniteEtale X) [IsGalois T] [IsMulCommutative (Aut T)],
          Nonempty (W ⟶ T) ↔ Nonempty (V ⟶ T)) ∧ PointedQuotient z (normSubgroup p W) V) ∧
    (∀ N : AddSubgroup (Classes p),
      (∃ V : FiniteEtale X, ConnectedSpace V.left ∧ normSubgroup p V = N) ↔
        IsOpen (N : Set (Classes p)) ∧ Finite (Classes p ⧸ N)) ∧
    (∀ N : AddSubgroup (Classes p), IsOpen (N : Set (Classes p)) →
      (Finite (Classes p ⧸ N) ↔ N.map (degree p) ≠ ⊥)) := by
  have := isIntegral_of_smooth_of_preconnectedSpace p
  obtain ⟨he, hc⟩ := proper_family_reciprocity p z j c f hj hs
  exact ⟨he, hc, fun W _ => exists_maximal_abelian_norm_subcover z W,
    hc.norm_iff, hc.finite_quotient_iff⟩

end HigherDimensionalClassFieldTheory.Wiesend
