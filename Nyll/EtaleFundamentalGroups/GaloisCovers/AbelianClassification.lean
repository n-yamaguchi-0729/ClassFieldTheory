/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.AbelianRealization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianComposition
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected

/-! # Domination and isomorphism of finite abelian Galois covers -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [ConnectedSpace X]
    {Ω L M : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    [Field M] [IsSepClosed M]
    (z : Spec (.of Ω) ⟶ X) (W : FiniteEtale X) [IsGalois W]
    (y : Spec (.of L) ⟶ W.left) (V : FiniteEtale X) [IsGalois V]
    [IsMulCommutative (Aut V)] (v : Spec (.of M) ⟶ V.left)

/-- An inclusion of abelianized images determines a unique map with given
value at one fibre point, provided that the target cover is abelian. -/
theorem abelianCover_existsUnique_hom_of_range_le
    (h : (abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range ≤
      (abelianFundamentalGroupHom (Y := X) v V.hom z).toMonoidHom.range)
    (a : (fiber z).obj W) (b : (fiber z).obj V) :
    ∃! i : W ⟶ V, (fiber z).map i a = b := by
  have hs : MulAction.stabilizer π₁ᵉᵗ(z) a ≤ MulAction.stabilizer π₁ᵉᵗ(z) b := by
    rw [← abelianCover_comap_range_eq_stabilizer z V v b, ← Subgroup.map_le_iff_le_comap,
      ← galoisCover_abelian_range_eq_map_stabilizer z W y a]
    exact h
  obtain ⟨i, hi⟩ := exists_hom_of_pointStabilizer_le (fiber z) W V a b hs
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  exact evaluation_injective_of_isConnected (fiber z) W V a (hj.trans hi.symm)

/-- A Galois cover dominates an abelian Galois cover exactly when their
abelianized images are ordered by inclusion. -/
theorem abelianCover_nonempty_hom_iff :
    Nonempty (W ⟶ V) ↔
      (abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range ≤
        (abelianFundamentalGroupHom (Y := X) v V.hom z).toMonoidHom.range := by
  constructor
  · rintro ⟨j⟩
    have : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
    have he := abelianFundamentalGroupHom_comp (Z := X) y j.left v V.hom z
    rw [MorphismProperty.Over.w j] at he
    rintro _ ⟨a, rfl⟩
    exact ⟨abelianFundamentalGroupHom y j.left v a, DFunLike.congr_fun he a⟩
  · intro h
    obtain ⟨i, -⟩ := (abelianCover_existsUnique_hom_of_range_le z W y V v h
      (Classical.arbitrary _) (Classical.arbitrary _)).exists
    exact ⟨i⟩

variable [IsMulCommutative (Aut W)]

/-- Equal abelianized images give a unique isomorphism carrying one chosen
fibre point to the other. -/
theorem abelianCover_existsUnique_iso_of_range_eq
    (h : (abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range =
      (abelianFundamentalGroupHom (Y := X) v V.hom z).toMonoidHom.range)
    (a : (fiber z).obj W) (b : (fiber z).obj V) :
    ∃! e : W ≅ V, (fiber z).map e.hom a = b := by
  obtain ⟨i, hi, hu⟩ := abelianCover_existsUnique_hom_of_range_le z W y V v h.le a b
  obtain ⟨j, hj⟩ := (abelianCover_existsUnique_hom_of_range_le z V v W y h.ge b a).exists
  refine ⟨⟨i, j, ?_, ?_⟩, hi, fun e he ↦ Iso.ext (hu e.hom he)⟩
  · apply evaluation_injective_of_isConnected (fiber z) W W a
    simp only [Functor.map_comp, FintypeCat.comp_apply, hi, hj]
    exact congrArg (fun f : (fiber z).obj W ⟶ (fiber z).obj W ↦ f a)
      ((fiber z).map_id W).symm
  · apply evaluation_injective_of_isConnected (fiber z) V V b
    simp only [Functor.map_comp, FintypeCat.comp_apply, hj, hi]
    exact congrArg (fun f : (fiber z).obj V ⟶ (fiber z).obj V ↦ f b)
      ((fiber z).map_id V).symm

/-- The image on abelianized fundamental groups classifies abelian Galois
covers up to isomorphism over the base scheme. -/
theorem abelianCover_nonempty_iso_iff :
    Nonempty (W ≅ V) ↔
      (abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range =
        (abelianFundamentalGroupHom (Y := X) v V.hom z).toMonoidHom.range := by
  constructor
  · rintro ⟨e⟩
    exact le_antisymm ((abelianCover_nonempty_hom_iff z W y V v).mp ⟨e.hom⟩)
      ((abelianCover_nonempty_hom_iff z V v W y).mp ⟨e.inv⟩)
  · intro h
    obtain ⟨e, -⟩ := (abelianCover_existsUnique_iso_of_range_eq z W y V v h
      (Classical.arbitrary _) (Classical.arbitrary _)).exists
    exact ⟨e⟩

end AlgebraicGeometry.FiniteEtale
