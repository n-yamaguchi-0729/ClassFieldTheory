/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianNormImage
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormComparison
public import Nyll.ProCGroups.Topologies.DenseOpenQuotient

/-! # The henselian, complete, classical and fundamental group norm quotients -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (U : Set (HeightOneSpectrum (𝓞 K))) (V : Set (HeightOneSpectrum (𝓞 L)))
    (h : ∀ w ∈ V, finitePlaceBelow (K := K) w ∈ U)

open IdeleGroup

local notation "C" => Classes K U
local notation "B" => Classes L V

section Norms

local notation "N" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom (classNorm K L U V h))
local notation "M" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom (henselianNorm K L U V h))

variable (hU : Uᶜ.Finite) (hV : Vᶜ.Finite)

/-- The norm test agrees in the henselian and the complete groups. -/
def henselianNormEquiv :
    (henselianClasses K U ⧸ M) ≃ₜ* (C ⧸ N) :=
  ProCGroups.denseOpenQuotientEquiv (henselianClasses K U).subtype continuous_subtypeVal
    (dense_henselianClasses K U hU).denseRange_subtypeVal (M)
    ⟨N, isOpen_classNorm_range K L U V h⟩ (comap_classNorm_range K L U V h hU hV)

@[simp]
theorem henselianNormEquiv_mk (x : henselianClasses K U) :
    henselianNormEquiv K L U V h hU hV (QuotientGroup.mk x) = QuotientGroup.mk x.val := rfl

@[simp]
theorem henselianNormEquiv_symm_mk (x : henselianClasses K U) :
    (henselianNormEquiv K L U V h hU hV).symm (QuotientGroup.mk x.val) = QuotientGroup.mk x :=
  (henselianNormEquiv K L U V h hU hV).symm_apply_eq.mpr
    (henselianNormEquiv_mk K L U V h hU hV x).symm

local notation "J" => MonoidHom.range (ideleClassNorm K L) ⊔ interiorUnitClasses K U

/-- The map to the classical norm quotient retains the correction
by interior units for extensions ramified on the open. -/
def henselianClassicalNormEquiv : (henselianClasses K U ⧸ M) ≃ₜ* (IdeleClassGroup K ⧸ J) :=
  (henselianNormEquiv K L U V h hU hV).trans (normEquiv K L U V h).symm

@[simp]
theorem henselianClassicalNormEquiv_mk (a : henselianIdeles K U) :
    henselianClassicalNormEquiv K L U V h hU hV
      (QuotientGroup.mk (fromHenselianIdele K U a)) = QuotientGroup.mk (toStandardClass K a) :=
  normEquiv_symm_mk K L U V h (toStandardClass K a)

end Norms

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (i : Y ⟶ Spec (.of (𝓞 L))) [IsOpenImmersion i]
    (f : Y ⟶ X)
    (hf : f ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L))))
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (z : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y)

local notation "P" => places K (Set.range j)
local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => curveReciprocity K j z
local notation "M" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom
  (henselianNorm K L _ _ (maps_places K L j i f hf)))
local notation "R" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom
  (abelianFundamentalGroupHom (X := Y) (Y := X) y f z))

/-- Henselian reciprocity modulo norms agrees with pushforward on
the abelianized fundamental groups of the actual two open curves. -/
def henselianNormComparison : (henselianClasses K P ⧸ M) ≃ₜ* (Π ⧸ R) :=
  (henselianNormEquiv K L _ _ (maps_places K L j i f hf)
    (finite_missing_places K j) (finite_missing_places L i)).trans
    (normComparison K L j i f hf z y)

@[simp]
theorem henselianNormComparison_mk (a : henselianClasses K P) :
    henselianNormComparison K L j i f hf z y (QuotientGroup.mk a) =
      QuotientGroup.mk (ρ a) :=
  normComparison_mk K L j i f hf z y a

@[simp]
theorem henselianNormComparison_symm_mk (a : henselianClasses K P) :
    (henselianNormComparison K L j i f hf z y).symm (QuotientGroup.mk (ρ a)) =
      QuotientGroup.mk a :=
  (henselianNormComparison K L j i f hf z y).symm_apply_eq.mpr
    (henselianNormComparison_mk K L j i f hf z y a).symm

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
