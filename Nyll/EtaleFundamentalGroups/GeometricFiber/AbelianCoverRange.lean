/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianBasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoverPointStabilizerAfterPath
public import Nyll.EtaleFundamentalGroups.GaloisCategories.NormalDomination

/-! # Images of Galois covers in the abelianized fundamental group -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [ConnectedSpace X]
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (z : Spec (.of Ω) ⟶ X) (W : FiniteEtale X) [IsGalois W]
    (y : Spec (.of L) ⟶ W.left)

local notation "Ab" => TopologicalAbelianization.mk

/-- The image attached to a Galois cover is the projection of the stabilizer of
any point of its fibre. The geometric point on the source may be chosen independently. -/
theorem galoisCover_abelian_range_eq_map_stabilizer (w : (fiber z).obj W) :
    (abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range =
      (MulAction.stabilizer π₁ᵉᵗ(z) w).map (Ab _) := by
  let s := (nonempty_fiber_iso (X := X) (y ≫ W.hom) z).some
  let w' := s.hom.app W (liftedFiberPointOverComposite W y)
  rw [stabilizer_eq_of_isGalois (fiber z) W w w', stabilizer_range_of_cover_path W y z s]
  ext g
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := TopologicalAbelianization.surjective_mk _ b
    exact ⟨s.conjAut (fundamentalGroupHom W.hom y a),
      ⟨a, rfl⟩, (abelianFundamentalGroupHom_mk (Y := X) y W.hom z s a).symm⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨Ab _ a, abelianFundamentalGroupHom_mk (Y := X) y W.hom z s a⟩

/-- Galois covers have open image on abelianized fundamental groups. -/
theorem isOpen_abelianRange_of_galoisCover :
    IsOpen ((abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range :
      Set (TopologicalAbelianization π₁ᵉᵗ(z))) := by
  let w : (fiber z).obj W := Classical.arbitrary _
  rw [galoisCover_abelian_range_eq_map_stabilizer z W y w]
  exact (QuotientGroup.isOpenMap_coe (N := Subgroup.closedCommutator π₁ᵉᵗ(z))) _
    (stabilizer_isOpen π₁ᵉᵗ(z) w)

/-- For abelian Galois covers, the preimage of the abelianized image recovers
the original point stabilizer in the full fundamental group. -/
theorem abelianCover_comap_range_eq_stabilizer [IsMulCommutative (Aut W)]
    (w : (fiber z).obj W) :
    (abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range.comap (Ab _) =
      MulAction.stabilizer π₁ᵉᵗ(z) w := by
  rw [galoisCover_abelian_range_eq_map_stabilizer z W y w]
  apply Subgroup.comap_map_eq_self
  rw [TopologicalAbelianization.ker_mk]
  exact closedCommutator_le_stabilizer_of_abelian_galois (fiber z) W w

end AlgebraicGeometry.FiniteEtale
