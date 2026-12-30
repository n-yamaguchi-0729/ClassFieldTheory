/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianComposition

/-! # Retracts on abelianized fundamental groups -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (x : Spec (.of Ω) ⟶ X) (f : X ⟶ Y) (y : Spec (.of L) ⟶ Y)

/-- A retraction on schemes gives a left inverse even with unrelated base points. -/
theorem abelianFundamentalGroupHom_leftInverse (g : Y ⟶ X) (h : f ≫ g = 𝟙 X) :
    Function.LeftInverse (abelianFundamentalGroupHom y g x)
      (abelianFundamentalGroupHom x f y) := by
  intro a
  have he := abelianFundamentalGroupHom_comp x f y g x
  rw [h, abelianFundamentalGroupHom_id] at he
  exact DFunLike.congr_fun he a

/-- An isomorphism induces a bijection for any two base points. -/
theorem abelianFundamentalGroupHom_bijective [IsIso f] :
    Function.Bijective (abelianFundamentalGroupHom x f y) :=
  ⟨(abelianFundamentalGroupHom_leftInverse x f y (inv f) (IsIso.hom_inv_id f)).injective,
    (abelianFundamentalGroupHom_leftInverse y (inv f) x f (IsIso.inv_hom_id f)).surjective⟩

end AlgebraicGeometry.FiniteEtale
