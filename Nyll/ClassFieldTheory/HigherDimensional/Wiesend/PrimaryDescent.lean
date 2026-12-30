/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FamilyRestriction
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.PrimaryCorrespondence

/-! # Descent of the primary trivialization property -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) [Smooth p] [IsSeparated p] [QuasiCompact p]

local notation "T" => AddCircle (1 : ℚ)

/-- Pull a primary character up and compose the resulting étale
neighbourhoods. Neither a bound nor descent of a chosen cover is needed. -/
theorem primaryTrivial_of_etale (q : Y ⟶ Spec (.of k)) [Smooth q] [IsSeparated q]
    [QuasiCompact q] (i : Y ⟶ X) [Etale i] (hi : i ≫ p = q)
    (h : PrimaryTrivial q) : PrimaryTrivial p := by
  intro ℓ hℓ θ hp hc
  let : TopologicalSpace T := ⊥
  apply etaleTrivial_of_mapClasses p q i hi θ
  exact h ℓ hℓ _ (fun a => hp (mapClasses q p i hi a))
    (hc.comp (continuous_mapClasses _ _ _ _))

variable {p}

omit [QuasiCompact p] in
/-- The primary condition is necessary for the open subgroup correspondence. -/
theorem OpenCorrespondence.primaryTrivial [IsIntegral X] {z : Spec (.of Ω) ⟶ X}
    (h : OpenCorrespondence p z) : PrimaryTrivial p := by
  intro _ _ θ _ hc
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  exact Interpolates.etaleTrivial p (h.interpolates isAddTorsion_rationalCircle θ hc)

end HigherDimensionalClassFieldTheory.Wiesend
