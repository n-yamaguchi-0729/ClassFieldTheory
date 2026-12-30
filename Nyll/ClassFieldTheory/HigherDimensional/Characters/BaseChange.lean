/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Characters.OpenInterpolation

/-! # Base change of an interpolating open set -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

variable {k L : Type u} [Field k] [Field L] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} [IsProper p] {χ : ChowZero p →+ T}
    {U : X.Opens} [IsIntegral U.toScheme]

/-- After base change on the surface, a shrunk open may be used with a
character obtained by composing with the pushforward. -/
theorem InterpolatesOn.preimage (h : InterpolatesOn χ U.ι)
    (q : Y ⟶ Spec (.of L)) [IsProper q] (f : Y ⟶ X) [IsProper f]
    [IsIntegral (f ⁻¹ᵁ U).toScheme] :
    InterpolatesOn (χ.comp (ChowZero.intrinsicPush q p f)) (f ⁻¹ᵁ U).ι :=
  h.intrinsicPush q f (f ∣_ U) (f ⁻¹ᵁ U).ι (isPullback_morphismRestrict f U).w

/-- The preimage of an interpolating open along a proper surjection from
an integral variety gives another nonempty interpolating open. -/
theorem InterpolatesOn.exists_preimage (h : InterpolatesOn χ U.ι)
    [IsIntegral Y] (q : Y ⟶ Spec (.of L)) [IsProper q] (f : Y ⟶ X)
    [IsProper f] [Surjective f] :
    ∃ _ : IsIntegral (f ⁻¹ᵁ U).toScheme,
      InterpolatesOn (χ.comp (ChowZero.intrinsicPush q p f)) (f ⁻¹ᵁ U).ι := by
  obtain ⟨x⟩ := (inferInstance : Nonempty U.toScheme)
  obtain ⟨y, hy⟩ := f.surjective x.val
  have hu : ((f ⁻¹ᵁ U) : Set Y).Nonempty := by
    refine ⟨y, show f y ∈ U from ?_⟩
    rw [hy]
    exact x.property
  have : Nonempty (f ⁻¹ᵁ U).toScheme := hu.to_subtype
  have : IsIntegral (f ⁻¹ᵁ U).toScheme := isIntegral_of_isOpenImmersion (f ⁻¹ᵁ U).ι
  exact ⟨inferInstance, h.preimage q f⟩

end HigherDimensionalClassFieldTheory
