/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.RelativeSequence
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TameCover
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.MainTheorem
public import Nyll.ClassFieldTheory.HigherDimensional.NormIsomorphism

/-! # Norms on the arithmetic relative tame group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {X R : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (g : X ⟶ R)

local notation "A" => RelativeClasses p g
local notation "q" => relativeQuotient p g

/-- A relative norm quotient in the full idèle class coordinates. -/
def relativeQuotientEquiv (N : AddSubgroup A) :
    (Classes p ⧸ N.comap q) ≃+ (A ⧸ N) :=
  QuotientAddGroup.liftEquiv (N.comap q) (φ := (QuotientAddGroup.mk' N).comp q)
    ((QuotientAddGroup.mk'_surjective _).comp (surjective_relativeQuotient p g))
    (by ext a; exact (QuotientAddGroup.eq_zero_iff (N := N) (q a)).symm)

@[simp]
theorem relativeQuotientEquiv_mk (N : AddSubgroup A) (a : Classes p) :
    relativeQuotientEquiv p g N (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (q a) := rfl

variable (hR : HasNumberModel R) (W : FiniteEtale X)

/-- The relative norm subgroup is the actual image of tame pushforward. -/
def relativeNorm (hR : HasNumberModel R) (W : FiniteEtale X) : AddSubgroup A :=
  (relativePush (W.hom ≫ p) p W.hom g hR).range

theorem relativeNorm_eq :
    relativeNorm p g hR W = (normSubgroup p W).map q := by
  ext a
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨x, rfl⟩ := surjective_relativeQuotient (W.hom ≫ p) (W.hom ≫ g) c
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨relativeQuotient (W.hom ≫ p) (W.hom ≫ g) c, rfl⟩

theorem isOpen_relativeNorm [IsIntegral X] [ConnectedSpace W.left] :
    IsOpen (relativeNorm p g hR W : Set A) := by
  rw [relativeNorm_eq]
  have ho : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
  exact ho _ (isOpen_normSubgroup p W)

variable [IsIntegral X] [IsDominant p] (hX : IsRegular X)
include hX

/-- Flatness forces finite index for every relative open subgroup. -/
theorem finite_relativeQuotient_of_isOpen (N : AddSubgroup A) (ho : IsOpen (N : Set A)) :
    Finite (A ⧸ N) := by
  have := finite_quotient_of_isOpen p hX (N.comap q) (ho.preimage (continuous_relativeQuotient p g))
  exact Finite.of_surjective _ (relativeQuotientEquiv p g N).surjective

variable {W} [ConnectedSpace W.left] (ht : TameCover p g W)
include ht

theorem TameCover.comap_norm :
    (relativeNorm p g hR W).comap q = normSubgroup p W := by
  rw [relativeNorm_eq, AddSubgroup.comap_map_eq_self]
  rw [relativeQuotient_ker]
  exact ht.wild_le p g hX

/-- The comparison with the ordinary norm quotient is reversible. -/
def TameCover.normEquiv (ht : TameCover p g W) (hX : IsRegular X) :
    (Classes p ⧸ normSubgroup p W) ≃+ (A ⧸ relativeNorm p g hR W) :=
  (QuotientAddGroup.quotientAddEquivOfEq (TameCover.comap_norm p g hR hX ht).symm).trans
    (relativeQuotientEquiv p g _)

@[simp]
theorem TameCover.normEquiv_mk (a : Classes p) :
    TameCover.normEquiv p g hR ht hX (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (q a) := rfl

theorem TameCover.index {L : Type u} [Field L] [IsSepClosed L] (y : Spec (.of L) ⟶ W.left) :
    Nat.card (A ⧸ relativeNorm p g hR W) ∣
      W.hom.finrank ((y ≫ W.hom) (IsLocalRing.closedPoint L)) := by
  rw [← Nat.card_congr (TameCover.normEquiv p g hR ht hX).toEquiv]
  exact norm_index_dvd_finrank p hX W y

variable {V : FiniteEtale X} [IsGalois V] [IsMulCommutative (Aut V)] (hv : TameCover p g V)
include hv

theorem hom_iff_relativeNorm_le :
    Nonempty (W ⟶ V) ↔ relativeNorm p g hR W ≤ relativeNorm p g hR V := by
  have := connectedSpace_left_of_isConnected V
  rw [hom_iff_normSubgroup_le p hX,
    ← TameCover.comap_norm p g hR hX ht, ← TameCover.comap_norm p g hR hX hv,
    AddSubgroup.comap_le_comap_of_surjective (surjective_relativeQuotient p g)]

theorem iso_iff_relativeNorm_eq [IsGalois W] [IsMulCommutative (Aut W)] :
    Nonempty (W ≅ V) ↔ relativeNorm p g hR W = relativeNorm p g hR V := by
  have := connectedSpace_left_of_isConnected V
  rw [iso_iff_norm_eq W V p hX, ← TameCover.comap_norm p g hR hX ht,
    ← TameCover.comap_norm p g hR hX hv]
  exact (AddSubgroup.comap_injective (f := q) (surjective_relativeQuotient p g)).eq_iff

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
