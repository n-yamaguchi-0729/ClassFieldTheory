/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CharacterGluing
public import Nyll.SchemeTheory.FiniteEtale.SmoothFiniteComplement
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Extension of discrete characters by purity -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [Smooth f] [QuasiCompact f]

include f

/-- On a smooth integral variety of dimension at least two, restriction
across a finite closed set is an equivalence on finite étale covers. -/
theorem isEquivalence_pullback_of_smooth_of_finite_compl
    (hdim : 2 ≤ topologicalKrullDim X) (U : X.Opens)
    (hfin : {x : X | x ∉ U}.Finite) : (pullback U.ι).IsEquivalence := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have : Nonempty U.toScheme := by
    by_contra he
    have : Finite X :=
      Set.finite_univ_iff.mp (hfin.subset fun x _ hx ↦ he ⟨⟨x, hx⟩⟩)
    have h : (2 : WithBot ℕ∞) ≤ 0 :=
      hdim.trans (topologicalKrullDim_zero_of_discreteTopology X)
    exact absurd h (by decide)
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNormalIntegral X := Smooth.isNormalIntegral_of_isIntegral f
  obtain ⟨hff⟩ := pullback_fullyFaithful_of_preserves_connected U.ι
    fun W _ ↦ EtaleFundamentalGroups.pullback_obj_isConnected_of_isOpenImmersion U.ι W
  exact
    { faithful := hff.faithful
      full := hff.full
      essSurj := pullback_essSurj_of_smooth_finite_complement f hdim U hfin }

variable (U V : X.Opens) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {A : Type*} [Group A] [TopologicalSpace A] [DiscreteTopology A]

local notation "i₁" => X.homOfLE (inf_le_left : U ⊓ V ≤ U)
local notation "i₂" => X.homOfLE (inf_le_right : U ⊓ V ≤ V)

/-- A pair of discrete representations agreeing on the overlap of two
opens of a smooth variety extends to the whole variety when its dimension
is at least two and the complement of the union is finite. -/
theorem exists_character_extension_of_smooth_finite_complement
    (hdim : 2 ≤ topologicalKrullDim X) (hfin : {x : X | x ∉ U ⊔ V}.Finite)
    (z : Spec (.of Ω) ⟶ (U ⊓ V).toScheme)
    (χ₁ : π₁ᵉᵗ(z ≫ i₁) →ₜ* A) (χ₂ : π₁ᵉᵗ(z ≫ i₂) →ₜ* A)
    (he : χ₁.comp (fundamentalGroupHom i₁ z) = χ₂.comp (fundamentalGroupHom i₂ z)) :
    ∃ χ : π₁ᵉᵗ(z ≫ (U ⊓ V).ι) →ₜ* A,
      χ.comp (pointedFundamentalGroupHom U.ι (z ≫ i₁) (z ≫ (U ⊓ V).ι)
        (by rw [Category.assoc, Scheme.homOfLE_ι])) = χ₁ ∧
      χ.comp (pointedFundamentalGroupHom V.ι (z ≫ i₂) (z ≫ (U ⊓ V).ι)
        (by rw [Category.assoc, Scheme.homOfLE_ι])) = χ₂ := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNormalIntegral X := Smooth.isNormalIntegral_of_isIntegral f
  have := isEquivalence_pullback_of_smooth_of_finite_compl f hdim (U ⊔ V) hfin
  exact exists_character_extension_of_essSurj_sup U V inferInstance z χ₁ χ₂ he

end AlgebraicGeometry.FiniteEtale
