/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.EtaleFundamentalGroups.GaloisCategories.Surjectivity
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianBasePoint

/-! # Surjectivity from connected pullbacks of finite étale covers -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (j : Y ⟶ X) {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (h : ∀ {V : Scheme.{u}} (g : V ⟶ X) [IsFinite g] [Etale g] [ConnectedSpace V],
      ConnectedSpace ↑(Limits.pullback j g))

include h

/-- A geometric criterion for surjectivity, using scheme-theoretic
connectedness and the usual order of the two projections. -/
theorem fundamentalGroupHom_surjective_of_connected_pullbacks
    (y : Spec (.of Ω) ⟶ Y) : Function.Surjective (fundamentalGroupHom j y) := by
  change Function.Surjective (autHomOfCompIso (pullback j) (pullbackFiberIso j y))
  apply ((autHomOfCompIso_surjective_tfae (fiber (y ≫ j)) (fiber y) (pullback j)
    (pullbackFiberIso j y)).out 3 1).mp
  intro W hW
  have : IsConnected W := hW
  have : ConnectedSpace W.left := connectedSpace_left_of_isConnected W
  have : IsFiniteEtale W.hom := W.prop
  have : ConnectedSpace ((pullback j).obj W).left :=
    (Limits.pullbackSymmetry W.hom j).hom.homeomorph.connectedSpace_iff.mpr
      (h (V := W.left) W.hom)
  exact isConnected_of_connectedSpace_left _

/-- The same criterion applies on abelianizations with independent base points. -/
theorem abelianFundamentalGroupHom_surjective_of_connected_pullbacks
    (y : Spec (.of Ω) ⟶ Y) (x : Spec (.of L) ⟶ X) :
    Function.Surjective (abelianFundamentalGroupHom y j x) :=
  (abelianBasePoint (y ≫ j) x).surjective.comp
    (TopologicalAbelianization.surjective_map_of_surjective _
      (fundamentalGroupHom_surjective_of_connected_pullbacks j h y))

end AlgebraicGeometry.FiniteEtale
