/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.HorizontalModulusPullback
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveIntegerConditions
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalCompactification

/-! # The horizontal ray modulus induced by an ambient ideal

The modulus is the actual inverse image of the ideal sheaf on the completed
curve. A power of the ambient boundary can therefore meet any given ray
bound on the curve. At complex infinity these bounds already suffice for
all open subgroups.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory IsDedekindDomain
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.KatoSaito

open Wiesend.Arithmetic

variable {X T : Scheme.{u}} (U : X.Opens)
    (K : Type u) [Field K] [Nonempty T] (j : T ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (g : Spec (.of (𝓞 K)) ⟶ X) (hg : g ⁻¹ᵁ U = j.opensRange)

local notation "P" => places K (Set.range j)
local notation "BI" => BoundaryIdeal K P
local notation "e" => boundaryIdealOrderIso K j.opensRange (Set.range_nonempty j)

/-- The boundary ideal of the completed horizontal curve induced by an ambient modulus. -/
def horizontalModulus (I : Modulus U) : BI :=
  (e).symm (curveModulus U j.opensRange g hg I)

theorem horizontalModulus_mono : Monotone (horizontalModulus U K j g hg) :=
  (e).symm.monotone.comp (curveModulus_mono U j.opensRange g hg)

theorem horizontalModulus_sheaf (I : Modulus U) :
    specIdealSheafOrderIso (𝓞 K) (horizontalModulus U K j g hg I).val = I.val.comap g :=
  congrArg Subtype.val ((e).apply_symm_apply (curveModulus U j.opensRange g hg I))

theorem horizontalModulus_le_prime_iff (I : Modulus U) (x : PrimeSpectrum (𝓞 K)) :
    (horizontalModulus U K j g hg I).val ≤ x.asIdeal ↔ g x ∈ I.val.support := by
  rw [← mem_support_integerIdeal, horizontalModulus_sheaf, Scheme.IdealSheafData.support_comap]
  rfl

variable [NumberField K]

/-- The finite primes detected by the pulled-back ray condition are exactly
those mapping into the vanishing locus of the ambient modulus. -/
theorem mem_horizontalModulus_support_iff (I : Modulus U) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ (rayModulus K (horizontalModulus U K j g hg I).val).finitePart.support ↔
      g (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 K)) ∈ I.val.support :=
  (mem_rayModulus_support_iff K _ (horizontalModulus U K j g hg I).property.1 v).trans
    (horizontalModulus_le_prime_iff U K j g hg I ⟨v.asIdeal, v.isPrime⟩)

theorem horizontalModulus_boundaryPower_support (n : ℕ) :
    (↑(rayModulus K (horizontalModulus U K j g hg (boundaryPower U n)).val).finitePart.support :
      Set (HeightOneSpectrum (𝓞 K))) = Pᶜ := by
  ext v
  rw [Finset.mem_coe, mem_horizontalModulus_support_iff]
  let x : PrimeSpectrum (𝓞 K) := ⟨v.asIdeal, v.isPrime⟩
  change g x ∉ U ↔ x ∉ j.opensRange
  rw [← hg]
  rfl

variable [IsNoetherian X]

omit [NumberField K] in
/-- Any ray bound on this horizontal curve is attained or refined by
pulling back a power of the global boundary ideal. -/
theorem horizontalModulus_boundaryPower_cofinal (J : BI) :
    ∃ n, horizontalModulus U K j g hg (boundaryPower U n) ≤ J := by
  obtain ⟨n, hn⟩ := curveModulus_boundaryPower_cofinal U j.opensRange g hg (e J)
  exact ⟨n, (e).symm_apply_le.mpr hn⟩

/-- Over a totally imaginary field, the ambient powers suffice to refine
an arbitrary open subgroup on a fixed horizontal curve. -/
theorem exists_horizontalModulus_condition_le [NumberField.IsTotallyComplex K]
    (W : OpenAddSubgroup (Additive (Wiesend.Arithmetic.Classes K P))) :
    ∃ n, integerRayCondition K j.opensRange
      (horizontalModulus U K j g hg (boundaryPower U n)) ≤ W := by
  obtain ⟨I, hi, h, hw⟩ := exists_modulusReduction_ker_le K P
    W.toAddSubgroup.toSubgroup W.isOpen
  let J : BI := ⟨I, hi, h⟩
  obtain ⟨n, hn⟩ := horizontalModulus_boundaryPower_cofinal U K j g hg J
  exact ⟨n, (integerRayCondition_mono K j.opensRange hn).trans
    (show integerRayCondition K j.opensRange J ≤ W from fun _ ha => hw ha)⟩

end HigherDimensionalClassFieldTheory.KatoSaito
