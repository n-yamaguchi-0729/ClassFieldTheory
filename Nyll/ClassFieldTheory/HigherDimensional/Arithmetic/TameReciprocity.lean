/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.TameAt
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.RelativePrincipal
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.OpenCurve

/-! # Positive upper groups in the étale fundamental group of an arithmetic curve -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory AlgebraicGeometry

variable {R T : Scheme.{u}} [IsIntegral T] (j : T ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (g : T ⟶ R)

local notation "V" => HeightOneSpectrum (𝓞 K)
local notation "S" => Spec (CommRingCat.of (𝓞 K))

open ProCGroups.Abelian AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups

local notation "Ω" => SeparableClosure K
local notation "G" => Gal(Ω/K)
local notation "M" => TopologicalAbelianization.mk G
local notation "η" => (ξ K Ω ≫ genericSource K j)
local notation "U" => places K (Set.range j)
local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(η)
local notation "π" => fieldSourceAbsoluteGaloisHom K Ω (genericSource K j)
local notation "ρ" => curveReciprocity K j η

theorem genericArtin (a : IdeleClassGroup K) :
    ρ (fromIdeleClass K U a) =
      TopologicalAbelianization.map π (absoluteArtin K a) := by
  have := IsNormalIntegral.of_isOpenImmersion j
  rw [curveReciprocity, schemeReciprocity_fromIdeleClass]
  obtain ⟨σ, he⟩ := TopologicalAbelianization.surjective_mk _ (absoluteArtin K a)
  rw [← he, TopologicalAbelianization.map_apply_mk, abelianBasePoint_mk η η (Iso.refl _)]
  rfl

theorem tameAt_generic_iff (A : Subgroup Π) (ho : IsOpen (A : Set Π)) (v : V) :
    TameAt K v ((A.comap (TopologicalAbelianization.mk _)).comap (π).toMonoidHom) ↔
      localPrincipal K U v ≤ A.comap (ρ).toMonoidHom := by
  let f := TopologicalAbelianization.map π
  let H := A.comap f.toMonoidHom
  have he : (A.comap (TopologicalAbelianization.mk _)).comap (π).toMonoidHom = H.comap M :=
    Subgroup.ext fun _ => Iff.rfl
  rw [he, tameAt_iff_principal K v H (ho.preimage f.continuous), localPrincipal,
    Subgroup.map_le_iff_le_comap]
  have eq : H.comap (absoluteArtin K).toMonoidHom =
      (A.comap (ρ).toMonoidHom).comap (fromIdeleClass K U).toMonoidHom := by
    ext a
    exact (congrArg (· ∈ A) (genericArtin K j a).symm).to_iff
  rw [eq]

/-- Tameness of the abelian generic action, tested on all places with
a centre on the base, in terms of the actual classes of this curve. -/
theorem relativeUnits_le_iff_tame (A : Subgroup Π) (ho : IsOpen (A : Set Π)) :
    relativeUnits K j g ≤ A.comap (ρ).toMonoidHom ↔ ∀ v : V, HasCentre K j g v →
      TameAt K v ((A.comap (TopologicalAbelianization.mk _)).comap (π).toMonoidHom) := by
  simp only [relativeUnits_le_iff, tameAt_generic_iff K j A ho]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
