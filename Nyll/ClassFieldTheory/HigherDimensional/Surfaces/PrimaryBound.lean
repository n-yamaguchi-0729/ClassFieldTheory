/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Surfaces.Exponent
public import Nyll.EtaleFundamentalGroups.Frobenius.Pencil
public import Nyll.ClassFieldTheory.HigherDimensional.Pencils.PrimaryBound

/-! # Bounding a primary character by a pencil of curves -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Surfaces

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}

/-- A nonempty open of the total space detects every finite quotient. -/
theorem surjective_pencil_open (F : PointedCurveFibration p)
    {U : Scheme.{u}} [Nonempty U] (j : U ⟶ F.Y) [IsOpenImmersion j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ U) :
    Function.Surjective (fundamentalGroupHom j z) := by
  have := F.integral
  have := F.smooth
  have := F.smoothBase
  have : Smooth F.π := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth F.toBase := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian F.Y := LocallyOfFiniteType.isLocallyNoetherian (F.π ≫ F.toBase)
  have : IsNormalIntegral F.Y := Smooth.isNormalIntegral_of_isIntegral (F.π ≫ F.toBase)
  exact fundamentalGroupHom_surjective_of_isOpenImmersion j z

variable [Finite k] [IsIntegral X] [IsProper p] [Smooth p] [GeometricallyIntegral p]
    (hp : IsProjectiveMorphism p) (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (F : PointedCurveFibration p) (χ : ChowZero p →+ T)
    (hσ : ∀ (E : Type u) [Field E] [Finite E] (w : Spec (.of E) ⟶ F.W),
      χ (ChowZero.fieldPoint p ((w ≫ F.σ) ≫ F.i)) = 0)

include hp hd hσ

/-- A single conjugacy class on the base suffices to bound a primary character.
Marked curves propagate the bound to all points, including boundary points. -/
theorem exists_exponent_of_pencil {ℓ : ℕ} (hℓ : ℓ.Prime) (hχ : IsPrimaryCharacter ℓ χ) :
    ∃ n : ℕ, 0 < n ∧ ∀ a, n • χ a = 0 := by
  obtain ⟨O, hO, ha, d, h⟩ := F.exists_primary_bound_quotient χ hσ hℓ hχ
  let F' := F.restrict O hO ha
  let U := F.openImage O
  have := F'.integralBase
  have := F'.integral
  have : Nonempty U.toScheme := (F.openImage_nonempty O hO).to_subtype
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  obtain ⟨i, hi, hw⟩ : ∃ i : U.toScheme ⟶ F'.Y, IsOpenImmersion i ∧ i ≫ F'.i = U.ι :=
    F.exists_isOpenImmersion_openImage O
  have := F'.smooth
  have := F'.fibres
  have : Smooth F'.π := SmoothOfRelativeDimension.smooth 1 _
  have := geometricallyConnected_of_geometricallyIrreducible F'.π
  let z := U.toScheme.algClosedPointHom (Classical.arbitrary _)
  obtain ⟨Q, _, _, _, _, δ, c, hs, hb⟩ := h ((z ≫ i) ≫ F'.π)
  let f := (δ.comp (fundamentalGroupHom F'.π (z ≫ i))).comp (fundamentalGroupHom i z)
  have hf : Function.Surjective f :=
    (hs.comp (fundamentalGroupHom_surjective_of_universallyOpen_geometricallyConnected
      F'.π (z ≫ i))).comp (surjective_pencil_open F' i z)
  refine ⟨Nat.card Q * ℓ ^ d, Nat.mul_pos Nat.card_pos (pow_pos hℓ.pos d),
    nsmul_eq_zero_of_fibre χ U.ι f hp hd
      (dense_fieldFrobeniusElements_pencil F' i z) hf c (ℓ ^ d) ?_⟩
  intro E _ _ x g hg he
  have ht := hb E (x ≫ i) _ ((hg.map i).map F'.π) (show IsConj c (f g) by rw [he])
  rw [Category.assoc x i, hw] at ht
  exact ht

end HigherDimensionalClassFieldTheory.Surfaces
