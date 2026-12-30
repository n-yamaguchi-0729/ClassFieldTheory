/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Characters.OpenInterpolation
public import Nyll.EtaleFundamentalGroups.Purity.CharacterPurity
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedComposition

/-! # Extending two interpolating characters across finitely many points -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Surfaces

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

variable {k Ω : Type u} [Field k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)} [IsProper p] [Smooth p]
    {χ : ChowZero p →+ T} {U V : X.Opens}
    [IsIntegral U.toScheme] [IsIntegral V.toScheme] [IsIntegral (U ⊓ V).toScheme]

/-- Two interpolating characters agree on the intersection by density there.
Purity extends the glued character, with a prescribed restriction to the intersection. -/
theorem exists_character_of_interpolations
    (hd : 2 ≤ topologicalKrullDim X) (hfin : {x : X | x ∉ U ⊔ V}.Finite)
    (hU : InterpolatesOn χ U.ι) (hV : InterpolatesOn χ V.ι)
    (z : Spec (.of Ω) ⟶ (U ⊓ V).toScheme) (hD : Dense (fieldFrobeniusElements z)) :
    ∃ φ : π₁ᵉᵗ(z ≫ (U ⊓ V).ι) →* M, @Continuous _ M _ ⊥ φ ∧
      ∀ {E : Type u} [Field E] [Finite E] {x : Spec (.of E) ⟶ (U ⊓ V).toScheme}
        {g : π₁ᵉᵗ(z)}, IsFieldFrobenius z x g →
          (φ (fundamentalGroupHom (U ⊓ V).ι z g)).toAdd =
            χ (ChowZero.fieldPoint p (x ≫ (U ⊓ V).ι)) := by
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  let i := X.homOfLE (inf_le_left : U ⊓ V ≤ U)
  let j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)
  have hi : i ≫ U.ι = (U ⊓ V).ι := Scheme.homOfLE_ι _ _
  have hj : j ≫ V.ι = (U ⊓ V).ι := Scheme.homOfLE_ι _ _
  obtain ⟨f, hc, hf⟩ := hU (z ≫ i)
  obtain ⟨g, hd', hg⟩ := hV (z ≫ j)
  let a : π₁ᵉᵗ(z ≫ i) →ₜ* M := ⟨f, hc⟩
  let b : π₁ᵉᵗ(z ≫ j) →ₜ* M := ⟨g, hd'⟩
  have he : a.comp (fundamentalGroupHom i z) = b.comp (fundamentalGroupHom j z) := by
    let c := a.comp (fundamentalGroupHom i z)
    let d := b.comp (fundamentalGroupHom j z)
    have ht : Set.EqOn c d (fieldFrobeniusElements z) := by
      rintro t ⟨E, _, _, x, hx⟩
      apply Multiplicative.toAdd.injective
      refine (hf (hx.map i)).trans (Eq.trans ?_ (hg (hx.map j)).symm)
      rw [Category.assoc, Category.assoc, hi, hj]
    exact ContinuousMonoidHom.ext fun t ↦ ht.closure c.continuous d.continuous (hD t)
  obtain ⟨φ, hφ, -⟩ := exists_character_extension_of_smooth_finite_complement
    p U V hd hfin z a b he
  refine ⟨φ.toMonoidHom, φ.continuous, ?_⟩
  intro E _ _ x t ht
  have hz : (z ≫ i) ≫ U.ι = z ≫ (U ⊓ V).ι := by rw [Category.assoc, hi]
  have hr : pointedFundamentalGroupHom U.ι (z ≫ i) (z ≫ (U ⊓ V).ι) hz
      (fundamentalGroupHom i z t) = fundamentalGroupHom (U ⊓ V).ι z t := by
    rw [pointedFundamentalGroupHom_apply]
    exact fundamentalGroupHom_comp_of_eq i U.ι _ hi.symm z hz t
  rw [← hr]
  refine (congrArg Multiplicative.toAdd
    (DFunLike.congr_fun hφ (fundamentalGroupHom i z t))).trans ((hf (ht.map i)).trans ?_)
  rw [Category.assoc, hi]

end HigherDimensionalClassFieldTheory.Surfaces
