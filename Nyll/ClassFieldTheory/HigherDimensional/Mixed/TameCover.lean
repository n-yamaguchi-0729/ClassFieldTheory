/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.WildMonodromy
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormClassification

/-! # Tame covers and arithmetic norm groups -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale ProCGroups.Abelian
open scoped FintypeCatDiscrete

variable {X R : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ))) (g : X ⟶ R)
    [QuasiCompact p] [IsSeparated p]

/-- Tameness of an arbitrary finite étale cover over the arithmetic base.
Every point in the geometric generic fibre of each curve is tested. -/
def TameCover (V : FiniteEtale X) : Prop :=
  ∀ C : ClosedCurve p, let y := C.model.generic
    ∀ v : (fiber (y ≫ C.inclusion)).obj V, C.model.TameStabilizer (C.inclusion ≫ g)
      ((MulAction.stabilizer π₁ᵉᵗ(y ≫ C.inclusion) v).comap
        (fundamentalGroupHom C.inclusion y).toMonoidHom)

variable [IsIntegral X]

/-- Wild inertia stays trivial on connected subcovers. -/
theorem TameCover.of_hom {W V : FiniteEtale X} [ConnectedSpace W.left] [IsGalois V]
    (h : TameCover p g W) (f : W ⟶ V) : TameCover p g V := by
  intro C y v
  let F := fiber (y ≫ C.inclusion)
  have : IsConnected W := isConnected_of_connectedSpace_left W
  obtain ⟨w, rfl⟩ := surjective_of_nonempty_fiber_of_isConnected F f v
  refine C.model.tameStabilizer_mono _ ?_ (h C w)
  intro γ hγ
  let t := fundamentalGroupHom C.inclusion y γ
  have hw : t.asIso.hom.app W w = w := hγ
  change t.asIso.hom.app V (F.map f w) = F.map f w
  exact (ConcreteCategory.congr_hom (t.asIso.hom.naturality f) w).trans
    (congrArg (F.map f) hw)

variable {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (z : Spec (.of Ω) ⟶ X) (V : FiniteEtale X) [IsGalois V] [IsMulCommutative (Aut V)]
    (y : Spec (.of L) ⟶ V.left)

local notation "I" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom
    (abelianFundamentalGroupHom (Y := X) y V.hom z))

/-- The quotient action attached to a connected abelian cover is tame
precisely when the cover itself is tame. -/
theorem tameQuotient_range_iff :
    TameQuotient p g z (I).toAddSubgroup ↔ TameCover p g V := by
  have h (C : ClosedCurve p) (w : (fiber (C.model.generic ≫ C.inclusion)).obj V) :
      ((MulAction.stabilizer π₁ᵉᵗ(C.model.generic ≫ C.inclusion) w).comap
        (fundamentalGroupHom C.inclusion C.model.generic).toMonoidHom) =
        ((I).comap
          (abelianFundamentalGroupHom C.model.generic C.inclusion z).toMonoidHom).comap
            (TopologicalAbelianization.mk _) := by
    let x := C.model.generic
    let t := (nonempty_fiber_iso (x ≫ C.inclusion) z).some
    let w' := (t.app V).hom w
    have hw : (t.app V).inv w' = w := FintypeCat.hom_inv_id_apply (t.app V) w
    ext γ
    rw [← hw, stabilizer_of_fiberIso_inv V _ _ t w',
      ← abelianCover_comap_range_eq_stabilizer z V y w']
    rfl
  constructor
  · intro ht C x w
    rw [h C w]
    exact ht C
  · intro ht C
    let w : (fiber (C.model.generic ≫ C.inclusion)).obj V := Classical.arbitrary _
    have hw := ht C w
    rw [h C w] at hw
    exact hw

variable [LocallyOfFiniteType p]

/-- Classification of abelian tame covers by the relative fundamental
group, before using arithmetic reciprocity. -/
theorem tameCover_iff_wildMonodromy :
    TameCover p g V ↔ wildMonodromy p g z ≤ (I).toAddSubgroup := by
  have := connectedSpace_left_of_isConnected V
  rw [wildMonodromy_le_iff p g z _ (isOpen_abelianFundamentalGroupHom_range z
    (show V.left ⟶ X from V.hom) y)]
  exact (tameQuotient_range_iff p g z V y).symm

variable [IsDominant p] (hX : IsRegular X)
include hX

/-- The arithmetic criterion in terms of norms of ordinary classes. -/
theorem tameCover_iff_wild_le :
    TameCover p g V ↔ relativeWild p g ≤ normSubgroup p V := by
  have := connectedSpace_left_of_isConnected V
  let x := X.algClosedPointHom (Classical.arbitrary X)
  let v := V.left.algClosedPointHom (Classical.arbitrary V.left)
  have he : normSubgroup p V =
      (abelianFundamentalGroupHom (Y := X) v V.hom x).toMonoidHom.range.toAddSubgroup.comap
        (reciprocity p x) := AddSubgroup.ext (mem_normSubgroup_iff p hX x V v)
  rw [← tameQuotient_range_iff p g x V v,
    tameQuotient_iff p g x _ (isOpen_abelianFundamentalGroupHom_range x
      (show V.left ⟶ X from V.hom) v), AddSubgroup.map_le_iff_le_comap, he]

/-- All connected tame covers give norms containing the wild relations. -/
theorem TameCover.wild_le {W : FiniteEtale X} [ConnectedSpace W.left] (h : TameCover p g W) :
    relativeWild p g ≤ normSubgroup p W := by
  let x := X.algClosedPointHom (Classical.arbitrary X)
  obtain ⟨T, _, _, ⟨f⟩, he, _⟩ := exists_maximal_abelian_norm_subcover p hX x W
  rw [← he]
  exact (tameCover_iff_wild_le p g T hX).mp (h.of_hom p g f)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
