/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.OpenNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ArithmeticReciprocity
public import Nyll.ProCGroups.Abelian.DenseQuotient

/-! # Arithmetic norm criterion for connected étale covers -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsDominant p]
    (hX : IsRegular X) (z : Spec (.of Ω) ⟶ X) (W : FiniteEtale X) [ConnectedSpace W.left]

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "N₀" => normSubgroup p W
local notation "Q" => Classes p ⧸ N₀
local notation "ρ" => reciprocity p z

include hX

theorem normSubgroup_corresponds : Corresponds ρ N₀ :=
  (arithmeticSequence_of_dominant p hX z).corresponds ⟨N₀, isOpen_normSubgroup p W⟩

variable (y : Spec (.of L) ⟶ W.left)

local notation "uπ" => abelianFundamentalGroupHom (X := W.left) (Y := X) y W.hom z
local notation "R" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom uπ)

/-- The norm subgroup is the full preimage of the image upstairs.
Its openness absorbs the connected component lost under reciprocity. -/
theorem mem_normSubgroup_iff (a : Classes p) :
    a ∈ N₀ ↔ (ρ a).toMul ∈ R := by
  have := isNormal_of_isRegular _ hX
  obtain ⟨_, _⟩ := normal_cover W
  let f : W.left ⟶ X := W.hom
  have : IsFiniteEtale f := W.prop
  have : Surjective f := IsFiniteEtale.surjective f
  have hW := isRegular_of_smooth f inferInstance hX
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨(reciprocity (f ≫ p) y b).toMul, reciprocity_push (f ≫ p) p f y z b⟩
  · rintro ⟨g, hg⟩
    obtain ⟨b, hb⟩ :=
      (arithmeticSequence_of_dominant (f ≫ p) hW y).surjective (Additive.ofMul g)
    have he : ρ (push (f ≫ p) p f b) = ρ a := by
      apply Additive.toMul.injective
      rw [← reciprocity_push (f ≫ p) p f y z b, hb]
      exact hg
    have hk : (ρ).ker ≤ N₀ := by
      rw [(arithmeticSequence_of_dominant p hX z).kernel, component_eq_iInf]
      exact iInf_le _ (⟨N₀, isOpen_normSubgroup p W⟩ : OpenAddSubgroup (Classes p))
    have hsub : a - push (f ≫ p) p f b ∈ (ρ).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, he, sub_self]
    simpa only [sub_add_cancel] using
      (N₀).add_mem (hk hsub) (show push (f ≫ p) p f b ∈ N₀ from ⟨b, rfl⟩)

theorem normSubgroup_preimage :
    let U : OpenSubgroup G := ⟨R, isOpen_abelianFundamentalGroupHom_range z
      (show W.left ⟶ X from W.hom) y⟩
    N₀ = (openPreimage ρ U).val := by
  intro U
  ext a
  rw [mem_openPreimage]
  exact mem_normSubgroup_iff p hX z W y a

/-- Identification of the norm quotient by the reciprocity formula. -/
theorem normSubgroup_quotient :
    ∃ e : Q ≃+ Additive (G ⧸ R), ∀ a,
      e (QuotientAddGroup.mk' N₀ a) =
        Additive.ofMul (QuotientGroup.mk' R (ρ a).toMul) := by
  have := (normSubgroup_corresponds p hX z W).2
  have : IsClosed (R : Set G) := (isCompact_range (uπ).continuous).isClosed
  have he : N₀ = ((QuotientGroup.mk' R).toAdditive.comp ρ).ker := by
    ext a
    rw [mem_normSubgroup_iff p hX z W y]
    exact (QuotientGroup.eq_one_iff (N := R) (ρ a).toMul).symm
  exact ⟨quotientEquivOfDense ρ
    (arithmeticSequence_of_dominant p hX z).surjective.denseRange N₀ R he,
    quotientEquivOfDense_mk _ _ _ _ he⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
