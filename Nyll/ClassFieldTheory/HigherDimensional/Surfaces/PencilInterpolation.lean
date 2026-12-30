/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Surfaces.PrimaryBound
public import Nyll.ClassFieldTheory.HigherDimensional.Characters.OpenInterpolation
public import Nyll.ClassFieldTheory.HigherDimensional.Surfaces.Interpolation
public import Nyll.ClassFieldTheory.HigherDimensional.Pencils.SectionQuotient

/-! # Interpolation along a pencil with a marked section -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Surfaces

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [IsIntegral X]
    {p : X ⟶ Spec (.of k)} [IsProper p] [Smooth p] [GeometricallyIntegral p]
    (hp : IsProjectiveMorphism p) (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (F : PointedCurveFibration p) (χ : ChowZero p →+ T)
    (hσ : ∀ (E : Type u) [Field E] [Finite E] (w : Spec (.of E) ⟶ F.W),
      χ (ChowZero.fieldPoint p ((w ≫ F.σ) ≫ F.i)) = 0)

include hp hd hσ

/-- A primary character trivial on the marked section is interpolated by a
character of a finite quotient over a nonempty open of the surface. -/
theorem exists_interpolating_open_of_pencil {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hχ : IsPrimaryCharacter ℓ χ) :
    ∃ (O : F.W.Opens) (_ : (O : Set F.W).Nonempty)
      (_ : IsIntegral (F.openImage O).toScheme), InterpolatesOn χ (F.openImage O).ι := by
  obtain ⟨n, hn, he⟩ := exists_exponent_of_pencil hp hd F χ hσ hℓ hχ
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨O, hO, ha, h⟩ := F.exists_section_quotient χ hσ n he
  let F' := F.restrict O hO ha
  let U := F.openImage O
  have := F'.integral
  have : Nonempty U.toScheme := (F.openImage_nonempty O hO).to_subtype
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  obtain ⟨i, hi, hw⟩ : ∃ i : U.toScheme ⟶ F'.Y, IsOpenImmersion i ∧ i ≫ F'.i = U.ι :=
    F.exists_isOpenImmersion_openImage O
  refine ⟨O, hO, inferInstanceAs (IsIntegral U.toScheme), ?_⟩
  intro Ω _ _ z
  obtain ⟨Q, _, _, _, _, δ, hs, hb⟩ := h (z ≫ i)
  let f := δ.comp (fundamentalGroupHom i z)
  have hf : Function.Surjective f := hs.comp (surjective_pencil_open F' i z)
  have hk {E : Type u} [Field E] [Finite E] {x : Spec (.of E) ⟶ U.toScheme}
      {g : π₁ᵉᵗ(z)} (hg : IsFieldFrobenius z x g) (he' : f g = 1) :
      χ (ChowZero.fieldPoint p (x ≫ U.ι)) = 0 := by
    have ht := hb E (x ≫ i) _ (hg.map i) he'
    rw [Category.assoc x i, hw] at ht
    exact ht
  obtain ⟨φ, hφ⟩ := exists_interpolation_on_quotient χ U.ι f hp hd
    (dense_fieldFrobeniusElements_pencil F' i z) hf hk
  let _ : TopologicalSpace M := ⊥
  have hc : Continuous φ := continuous_of_discreteTopology
  exact ⟨φ.comp f.toMonoidHom, hc.comp f.continuous, hφ⟩

end HigherDimensionalClassFieldTheory.Surfaces
