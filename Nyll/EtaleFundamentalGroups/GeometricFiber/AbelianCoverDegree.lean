/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverDegree
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianBasePoint

/-! # Index of the image of a cover after abelianization -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ X) (f : X ⟶ Y) (y : Spec (.of Ω') ⟶ Y)

local notation "πab" => abelianFundamentalGroupHom x f y

/-- A connected finite étale cover of rank `n` has image of index dividing `n`
on topological abelianizations, for any choices of the two base points. -/
theorem abelianFundamentalGroupHom_index_dvd_finrank [IsFiniteEtale f] :
    (πab).toMonoidHom.range.index ∣ f.finrank ((x ≫ f) (IsLocalRing.closedPoint Ω)) := by
  let q := (abelianBasePoint (x ≫ f) y).toMonoidHom.comp
    (TopologicalAbelianization.mk π₁ᵉᵗ(x ≫ f))
  have hq : Function.Surjective q := (abelianBasePoint _ _).surjective.comp
    (TopologicalAbelianization.surjective_mk _)
  have h : (fundamentalGroupHom f x).toMonoidHom.range ≤
      (πab).toMonoidHom.range.comap q := by
    rintro _ ⟨g, rfl⟩
    refine ⟨TopologicalAbelianization.mk _ g, ?_⟩
    change abelianBasePoint (x ≫ f) y (TopologicalAbelianization.map (fundamentalGroupHom f x)
      (TopologicalAbelianization.mk _ g)) = _
    rw [TopologicalAbelianization.map_apply_mk]
    rfl
  rw [← Subgroup.index_comap_of_surjective _ hq]
  have : ConnectedSpace (mk f).left := ‹ConnectedSpace X›
  have he : (fundamentalGroupHom f x).toMonoidHom.range.index =
      f.finrank ((x ≫ f) (IsLocalRing.closedPoint Ω)) :=
    (fundamentalGroupHom_injective_and_index_eq_finrank (mk f) x).2
  rw [← he]
  exact Subgroup.index_dvd_of_le h

end AlgebraicGeometry.FiniteEtale
