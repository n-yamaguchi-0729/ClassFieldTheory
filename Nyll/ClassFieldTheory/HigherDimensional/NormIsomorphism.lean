/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormClassification
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.NormClassification
public import Nyll.EtaleFundamentalGroups.GaloisCovers.AbelianClassification

/-! # Uniqueness of covers from their norm groups -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open scoped FintypeCatDiscrete

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X : Scheme.{u}} [IsIntegral X]
    (W : FiniteEtale X) [IsGalois W] [IsMulCommutative (Aut W)]
    (V : FiniteEtale X) [IsGalois V] [IsMulCommutative (Aut V)]

private theorem pointed_iso_of_maps (z : Spec (.of Ω) ⟶ X) (i : W ⟶ V) (j : V ⟶ W)
    (a : (fiber z).obj W) (b : (fiber z).obj V) :
    ∃! e : W ≅ V, (fiber z).map e.hom a = b := by
  have := connectedSpace_left_of_isConnected W
  have := connectedSpace_left_of_isConnected V
  let y := W.left.algClosedPointHom (Classical.arbitrary W.left)
  let v := V.left.algClosedPointHom (Classical.arbitrary V.left)
  exact abelianCover_existsUnique_iso_of_range_eq z W y V v
    (le_antisymm ((abelianCover_nonempty_hom_iff z W y V v).mp ⟨i⟩)
      ((abelianCover_nonempty_hom_iff z V v W y).mp ⟨j⟩)) a b

section Geometric

variable {k : Type u} [Field k] [Finite k] (p : X ⟶ Spec (.of k)) [Smooth p]
    [QuasiCompact p] [IsSeparated p]

theorem existsUnique_iso_of_norm_eq (h : normSubgroup p W = normSubgroup p V)
    (z : Spec (.of Ω) ⟶ X) (a : (fiber z).obj W) (b : (fiber z).obj V) :
    ∃! e : W ≅ V, (fiber z).map e.hom a = b := by
  have := connectedSpace_left_of_isConnected W
  have := connectedSpace_left_of_isConnected V
  obtain ⟨i⟩ := (hom_iff_normSubgroup_le W V).mpr h.le
  obtain ⟨j⟩ := (hom_iff_normSubgroup_le V W).mpr h.ge
  exact pointed_iso_of_maps W V z i j a b

theorem iso_iff_norm_eq :
    Nonempty (W ≅ V) ↔ normSubgroup p W = normSubgroup p V := by
  have := connectedSpace_left_of_isConnected W
  have := connectedSpace_left_of_isConnected V
  constructor
  · rintro ⟨e⟩
    exact le_antisymm ((hom_iff_normSubgroup_le W V).mp ⟨e.hom⟩)
      ((hom_iff_normSubgroup_le V W).mp ⟨e.inv⟩)
  intro h
  let z := X.algClosedPointHom (Classical.arbitrary X)
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected (fiber z) W
  obtain ⟨b⟩ := nonempty_fiber_of_isConnected (fiber z) V
  exact ⟨(existsUnique_iso_of_norm_eq W V p h z a b).exists.choose⟩

end Geometric

namespace Mixed

variable (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p]
    [IsSeparated p] [IsDominant p] (hX : IsRegular X)

include hX

theorem existsUnique_iso_of_norm_eq (h : normSubgroup p W = normSubgroup p V)
    (z : Spec (.of Ω) ⟶ X) (a : (fiber z).obj W) (b : (fiber z).obj V) :
    ∃! e : W ≅ V, (fiber z).map e.hom a = b := by
  have := connectedSpace_left_of_isConnected W
  have := connectedSpace_left_of_isConnected V
  obtain ⟨i⟩ := (hom_iff_normSubgroup_le p hX W V).mpr h.le
  obtain ⟨j⟩ := (hom_iff_normSubgroup_le p hX V W).mpr h.ge
  exact pointed_iso_of_maps W V z i j a b

theorem iso_iff_norm_eq :
    Nonempty (W ≅ V) ↔ normSubgroup p W = normSubgroup p V := by
  have := connectedSpace_left_of_isConnected W
  have := connectedSpace_left_of_isConnected V
  constructor
  · rintro ⟨e⟩
    exact le_antisymm ((hom_iff_normSubgroup_le p hX W V).mp ⟨e.hom⟩)
      ((hom_iff_normSubgroup_le p hX V W).mp ⟨e.inv⟩)
  intro h
  let z := X.algClosedPointHom (Classical.arbitrary X)
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected (fiber z) W
  obtain ⟨b⟩ := nonempty_fiber_of_isConnected (fiber z) V
  exact ⟨(existsUnique_iso_of_norm_eq W V p hX h z a b).exists.choose⟩

end Mixed

end HigherDimensionalClassFieldTheory.Wiesend
