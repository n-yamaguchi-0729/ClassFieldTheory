/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianCoverRange
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianCoverDegree
import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianComposition
public import Nyll.EtaleFundamentalGroups.GaloisCategories.PointStabilizerMorphism

/-! # Domination of an abelian Galois cover by a connected cover -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [ConnectedSpace X]
    {Ω L M : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    [Field M] [IsSepClosed M] (z : Spec (.of Ω) ⟶ X)

/-- The abelianized image is open, including for non-Galois covers. -/
theorem isOpen_abelianFundamentalGroupHom_range [ConnectedSpace Y]
    (f : Y ⟶ X) [IsFiniteEtale f] (y : Spec (.of L) ⟶ Y) :
    IsOpen (Set.range (abelianFundamentalGroupHom y f z)) := by
  have hn := Scheme.Hom.one_le_finrank_map f (y (IsLocalRing.closedPoint L))
  have hd := abelianFundamentalGroupHom_index_dvd_finrank y f z
  have : (abelianFundamentalGroupHom y f z).toMonoidHom.range.FiniteIndex :=
    ⟨fun he ↦ (Nat.ne_of_gt hn) (zero_dvd_iff.mp (he ▸ hd))⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex
    (abelianFundamentalGroupHom y f z).toMonoidHom.range
    (isCompact_range (abelianFundamentalGroupHom y f z).continuous).isClosed

/-- Only the target has to be abelian Galois. The criterion does not
depend on any choice of points in the geometric fibres. -/
theorem hom_iff_abelian_range_le (W : FiniteEtale X) [ConnectedSpace W.left]
    (y : Spec (.of L) ⟶ W.left) (V : FiniteEtale X) [IsGalois V]
    [IsMulCommutative (Aut V)] (v : Spec (.of M) ⟶ V.left) :
    Nonempty (W ⟶ V) ↔
      (abelianFundamentalGroupHom (X := W.left) (Y := X) y W.hom z).toMonoidHom.range ≤
      (abelianFundamentalGroupHom (X := V.left) (Y := X) v V.hom z).toMonoidHom.range := by
  have : IsConnected W := isConnected_of_connectedSpace_left W
  have : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
  constructor
  · rintro ⟨j⟩
    have he := abelianFundamentalGroupHom_comp (Z := X) y j.left v V.hom z
    rw [MorphismProperty.Over.w j] at he
    rintro _ ⟨a, rfl⟩
    exact ⟨abelianFundamentalGroupHom y j.left v a, DFunLike.congr_fun he a⟩
  · intro h
    let s := (nonempty_fiber_iso (X := X) (y ≫ W.hom) z).some
    let a := s.hom.app W (liftedFiberPointOverComposite W y)
    let b : (fiber z).obj V := Classical.arbitrary _
    have hs : MulAction.stabilizer π₁ᵉᵗ(z) a ≤ MulAction.stabilizer π₁ᵉᵗ(z) b := by
      rw [← abelianCover_comap_range_eq_stabilizer z V v b,
        stabilizer_range_of_cover_path W y z s]
      rintro _ ⟨g, rfl⟩
      exact h ⟨TopologicalAbelianization.mk _ g,
        abelianFundamentalGroupHom_mk (Y := X) y W.hom z s g⟩
    obtain ⟨j, _⟩ := exists_hom_of_pointStabilizer_le (fiber z) W V a b hs
    exact ⟨j⟩

end AlgebraicGeometry.FiniteEtale
