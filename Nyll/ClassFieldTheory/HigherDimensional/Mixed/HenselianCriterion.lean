/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianNormImage
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormCriterion

/-! # The henselian norm condition via the abelianized fundamental group -/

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
local notation "N₀" => henselianNormSubgroup p W
local notation "Q" => HenselianClasses p ⧸ N₀
local notation "ρ" => henselianReciprocity p z

include hX

theorem henselianNormSubgroup_corresponds : Corresponds ρ N₀ :=
  (arithmeticSequence_of_dominant p hX z).henselian_corresponds
    ⟨N₀, isOpen_henselianNormSubgroup p W⟩

variable (y : Spec (.of L) ⟶ W.left)

local notation "uπ" => abelianFundamentalGroupHom (X := W.left) (Y := X) y W.hom z
local notation "R" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom uπ)

/-- Membership is detected by reciprocity on the base. -/
theorem mem_henselianNormSubgroup_iff (a : HenselianClasses p) :
    a ∈ N₀ ↔ (ρ a).toMul ∈ R := by
  rw [henselianNormSubgroup_eq]
  exact mem_normSubgroup_iff p hX z W y (henselianInclusion p a)

/-- The same pointed Galois quotient is obtained before completion of local fields. -/
theorem henselianNormSubgroup_quotient :
    ∃ e : Q ≃+ Additive (G ⧸ R), ∀ a,
      e (QuotientAddGroup.mk' N₀ a) =
        Additive.ofMul (QuotientGroup.mk' R (ρ a).toMul) := by
  obtain ⟨e, he⟩ := normSubgroup_quotient p hX z W y
  exact ⟨(henselianNormEquiv p W).toAddEquiv.trans e, fun a => he (henselianInclusion p a)⟩

omit hX [IsDominant p] in
theorem henselianNormSubgroup_le_iff (V : FiniteEtale X) [ConnectedSpace V.left] :
    N₀ ≤ henselianNormSubgroup p V ↔ normSubgroup p W ≤ normSubgroup p V := by
  rw [henselianNormSubgroup_eq, henselianNormSubgroup_eq]
  exact (henselianOpenEquiv p).le_iff_le
    (x := ⟨normSubgroup p W, isOpen_normSubgroup p W⟩)
    (y := ⟨normSubgroup p V, isOpen_normSubgroup p V⟩)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
