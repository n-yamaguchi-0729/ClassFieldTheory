/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.FundamentalGroup
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.PrimeSymbol
public import Nyll.EtaleFundamentalGroups.Frobenius.IdealLift

/-! # Finite abelian restrictions of an actual closed-point Frobenius -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian EtaleFundamentalGroups

variable {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (p : Spec (.of K) ⟶ X) [IsDominant p] [IsPreimmersion p] [QuasiCompact p]
    (hp : p ≫ j = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))

local notation "Ω" => SeparableClosure K
local notation "η" => (ξ K Ω ≫ p)
local notation "U" => places K (Set.range j)
local notation "G" => TopologicalAbelianization Gal(Ω/K)
local notation "π" => TopologicalAbelianization π₁ᵉᵗ(η)
local notation "ρ" => TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom K Ω p)
local notation "D" => Subgroup.connectedComponentOfOne (Classes K U)

attribute [local instance] Ideal.Quotient.field

open GlobalClassFieldTheory.Reciprocity

variable (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ places K (Set.range j))
    (x : Spec (.of (𝓞 K ⧸ v.asIdeal)) ⟶ X)
    (hx : x ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk v.asIdeal)))

local notation "aᵥ" => IdeleGroup.toStandardClass K (IdeleGroup.finitePrimeIdele v)

include hp hv hx in
/-- Restrict any generic lift of the geometric fibre action of arithmetic
Frobenius to a finite abelian extension étale over the open. -/
theorem primeLift_restrict (σ : Gal(Ω/K))
    (hσ : IsFieldFrobenius η x (fieldSourceAbsoluteGaloisHom K Ω p σ))
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsAbelianGalois K E] [NumberField E]
    (hE : unitKernel K U ≤ E.fixingSubgroup) :
    AlgEquiv.restrictNormalHom E σ = arithmeticGlobalNormResidueMonoidHom K E aᵥ := by
  have := (genericKernel_test K j p hp E).2.mp hE
  let τ := AlgEquiv.restrictNormalHom E σ
  let d := (NumberField.RingOfIntegers.mapAlgEquiv τ).toAlgHom
  let i := (algebraMap E Ω).comp (algebraMap (𝓞 E) E)
  have hi : Spec.map (CommRingCat.ofHom i) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 E))) = η ≫ j := by
    rw [Category.assoc, hp, ← Spec.map_comp]
    change _ = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))
  have hs (b : 𝓞 E) : i (d b) = σ (i b) := AlgEquiv.restrictNormal_commutes σ E b.val
  obtain ⟨Q, hQ, hl, hf⟩ := hσ.exists_prime_lift j hx d i hi hs
  let w : HeightOneSpectrum (𝓞 E) := ⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have hu := (unitKernel_le_iff_primes K (Set.range j) E).mp hE
  have he : PrimeSpectrum.comap (algebraMap (𝓞 K) (𝓞 E)) ⟨Q, hQ⟩ =
      ⟨v.asIdeal, v.isPrime⟩ := PrimeSpectrum.ext hl.over.symm
  exact eq_prime_symbol K E v w hl (hu ⟨Q, hQ⟩ (he.symm ▸ hv)) τ hf

include hp hv hx in
/-- The image of the arithmetic prime idèle is the actual finite-field
Frobenius class. No ramification at omitted places is excluded. -/
theorem genericEquiv_prime :
    genericEquiv K j p hp (QuotientGroup.mk (absoluteArtin K aᵥ)) =
      fieldPointFrobenius η x := by
  obtain ⟨g, hg⟩ := exists_fieldFrobenius η x
  obtain ⟨σ, rfl⟩ := fieldSourceAbsoluteGaloisHom_surjective K Ω p g
  obtain ⟨τ, ht⟩ := TopologicalAbelianization.surjective_mk _ (absoluteArtin K aᵥ)
  have h : (QuotientGroup.mk (absoluteArtin K aᵥ) : ArtinQuotient K U) =
      QuotientGroup.mk (TopologicalAbelianization.mk _ σ) := by
    rw [← ht, QuotientGroup.eq_iff_div_mem, ← map_div]
    refine mem_of_finite_tests K (τ / σ) _ (isClosed_unitImage K U) ?_
    intro E hf ha he
    let : NumberField E := NumberField.of_module_finite K E
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_div,
      absoluteArtin_restrict K E aᵥ τ ht,
      primeLift_restrict K j p hp v hv x hx σ hg E he]
    exact div_eq_one.mpr rfl
  rw [h, genericEquiv_mk, TopologicalAbelianization.map_apply_mk]
  exact hg.abelian

variable {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ X)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)

include hp hv hx in
/-- Closed prime compatibility at any geometric base point. -/
theorem schemeReciprocity_prime :
    schemeReciprocity K j p hp z (fromIdeleClass K U aᵥ) = fieldPointFrobenius z x := by
  rw [schemeReciprocity_fromIdeleClass, ← genericEquiv_mk K j p hp,
    genericEquiv_prime K j p hp v hv x hx, abelianBasePoint_fieldPointFrobenius]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
