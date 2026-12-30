/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.ClassFieldTheory
public import Nyll.SchemeTheory.Cycles.Zero.Spectrum
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianRetraction

/-! # Class field theory for the spectrum of a finite field -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X)

local notation "κ" => AlgebraicClosure k
local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => AddMonoidHom.toMultiplicativeLeft (reciprocity p z)
local notation "d" => AddMonoidHom.toMultiplicative (ChowZero.degree p)

/-- On the base itself the abelianized arithmetic homomorphism is bijective
for any geometric point. -/
theorem abelianArithmetic_bijective_spec (x : Spec (.of Ω) ⟶ Spec (.of k)) :
    Function.Bijective (abelianArithmetic k κ (𝟙 _) x) :=
  (finiteFieldAbelianEquiv k κ).symm.bijective.comp
    (abelianFundamentalGroupHom_bijective x (𝟙 _) (ξ k κ))

/-- A degree isomorphism and an injective arithmetic map suffice when there
is no geometric abelian part. -/
theorem isClassFieldTheory_of_degree_bijective
    (ha : Function.Injective (abelianArithmetic k κ p z))
    (he : Function.Bijective (ChowZero.degree p)) : IsClassFieldTheory p z := by
  have : Subsingleton (ChowZero.degree p).ker :=
    ⟨fun a b ↦ Subtype.ext (he.1 (a.property.trans b.property.symm))⟩
  exact ⟨inferInstance, fun _ _ h ↦ he.1 (degree_eq_of_reciprocity_eq p z h),
    reciprocity_denseRange_of_arithmetic_injective p z ha he.2⟩

/-- Class field theory of the spectrum of a finite field, with arithmetic Frobenius. -/
theorem isClassFieldTheory_spec (x : Spec (.of Ω) ⟶ Spec (.of k)) :
    IsClassFieldTheory (𝟙 _) x :=
  isClassFieldTheory_of_degree_bijective _ x (abelianArithmetic_bijective_spec x).1
    (ChowZero.degree_bijective_spec k)

end HigherDimensionalClassFieldTheory
