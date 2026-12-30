/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Surfaces.Gluing
public import Nyll.ClassFieldTheory.HigherDimensional.Characters.BaseChange
public import Nyll.ClassFieldTheory.HigherDimensional.Characters.Interpolation
public import Nyll.ClassFieldTheory.HigherDimensional.Surfaces.Extension
public import Nyll.EtaleFundamentalGroups.Frobenius.Pencil
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PencilImage

/-! # Interpolation by a global character after gluing two opens -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Surfaces

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [IsIntegral X]
    {p : X ⟶ Spec (.of k)} [IsProper p] [Smooth p] [GeometricallyIntegral p]

/-- Interpolate on the whole projective surface from two opens. The second open
comes from a pencil, which gives density on the intersection. The first open
may have been obtained by extending the field of constants. -/
theorem exists_character_of_pencil_cover (hp : IsProjectiveMorphism p)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (F : PointedCurveFibration p) (O : F.W.Opens) {U : X.Opens}
    [IsIntegral U.toScheme] [IsIntegral (F.openImage O).toScheme]
    {χ : ChowZero p →+ T} (hU : InterpolatesOn χ U.ι)
    (hV : InterpolatesOn χ (F.openImage O).ι)
    (hfin : {x : X | x ∉ U ⊔ F.openImage O}.Finite) :
    ∃ (A : Type u) (_ : Field A) (_ : IsSepClosed A) (z : Spec (.of A) ⟶ X),
      let _ : TopologicalSpace T := ⊥
      ∃ ψ : Additive (TopologicalAbelianization π₁ᵉᵗ(z)) →ₜ+ T,
        ψ.toAddMonoidHom.comp (reciprocity p z) = χ := by
  let V := F.openImage O
  have hn : Nonempty (U ⊓ V).toScheme := by
    obtain ⟨u⟩ := (inferInstance : Nonempty U.toScheme)
    obtain ⟨v⟩ := (inferInstance : Nonempty V.toScheme)
    exact (nonempty_preirreducible_inter U.isOpen V.isOpen
      ⟨u.val, u.property⟩ ⟨v.val, v.property⟩).to_subtype
  have : IsIntegral (U ⊓ V).toScheme := isIntegral_of_isOpenImmersion (U ⊓ V).ι
  obtain ⟨i, hi, -⟩ := F.exists_isOpenImmersion_openImage O
  let j := X.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ i ≫ Limits.pullback.snd O.ι F.π
  have : IsOpenImmersion j := by
    unfold j
    infer_instance
  let z := (U ⊓ V).toScheme.algClosedPointHom (Classical.arbitrary _)
  have hD := dense_fieldFrobeniusElements_pencil F j z
  have hdim : 2 ≤ topologicalKrullDim X := by
    rw [hd]
    norm_num
  obtain ⟨φ, hc, he⟩ := exists_character_of_interpolations hdim hfin hU hV z hD
  refine ⟨_, inferInstance, inferInstance, z ≫ (U ⊓ V).ι,
    exists_character_of_interpolation φ hc ?_⟩
  exact fun h ↦ interpolation_of_open χ (U ⊓ V).ι hp hd hD φ hc he h

end HigherDimensionalClassFieldTheory.Surfaces
