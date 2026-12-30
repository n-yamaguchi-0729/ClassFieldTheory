/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianBasePoint
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # Abelianization of a bijection on fundamental groups -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [ConnectedSpace Y]
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]

/-- A bijection of fundamental groups remains bijective after passing to
topological abelianizations and changing the base point. -/
theorem abelianFundamentalGroupHom_bijective_of_bijective
    (x : Spec (.of Ω) ⟶ X) (f : X ⟶ Y) (y : Spec (.of L) ⟶ Y)
    (h : Function.Bijective (fundamentalGroupHom f x)) :
    Function.Bijective (abelianFundamentalGroupHom x f y) := by
  let u := fundamentalGroupHom f x
  let e := ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 u.toMonoidHom u.continuous h
  have he : TopologicalAbelianization.map u =
      ContinuousMonoidHom.ofClass (TopologicalAbelianization.congr e) := by
    apply TopologicalAbelianization.hom_ext
    intro a
    rw [TopologicalAbelianization.map_apply_mk]
    exact (TopologicalAbelianization.congr_apply_mk e a).symm
  unfold abelianFundamentalGroupHom
  rw [he]
  exact (abelianBasePoint (x ≫ f) y).bijective.comp
    (TopologicalAbelianization.congr e).bijective

end AlgebraicGeometry.FiniteEtale
