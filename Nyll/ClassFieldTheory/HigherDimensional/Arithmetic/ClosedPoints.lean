/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.IntegerOpen
public import Nyll.EtaleFundamentalGroups.Frobenius.Spectrum
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.ResidueFieldMap
import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedModel

/-! # Actual closed points and the nonarchimedean places on an arithmetic open -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped nonZeroDivisors
attribute [local instance] Ideal.Quotient.field

variable {X : Scheme.{u}}
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]

local notation "U" => places K (Set.range j)
variable (v : places K (Set.range j))

local notation "κ" => (𝓞 K ⧸ v.val.asIdeal)
local notation "xᵥ" => (primeSource K j v (IsLocalRing.closedPoint κ))

theorem jacobson_spec_integers : JacobsonSpace (Spec (.of (𝓞 K))) := by
  have : IsJacobsonRing ℤ := FieldTheory.int_isJacobsonRing
  exact PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mp
    (isJacobsonRing_of_finiteType (A := ℤ) (B := 𝓞 K))

/-- The closed point of the open corresponding to an interior finite prime. -/
def primePoint : closedPoints X := by
  let y : PrimeSpectrum (𝓞 K) := ⟨v.val.asIdeal, v.val.isPrime⟩
  refine ⟨xᵥ, mem_closedPoints_iff.mpr ?_⟩
  have h : IsClosed ({y} : Set (PrimeSpectrum (𝓞 K))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mpr v.val.isMaximal
  have hy : ({xᵥ} : Set X) = j ⁻¹' {y} := by
    ext a
    change a = xᵥ ↔ j a = y
    rw [show y = j xᵥ from (primeSource_image K j v _).symm]
    exact j.isOpenEmbedding.injective.eq_iff.symm
  rw [hy]
  exact h.preimage j.continuous

theorem primePoint_image :
    j (primePoint K j v).val = (⟨v.val.asIdeal, v.val.isPrime⟩ : PrimeSpectrum (𝓞 K)) :=
  primeSource_image K j v _

theorem primePoint_bijective : Function.Bijective (primePoint K j) := by
  constructor
  · intro v w h
    have he := congrArg (fun x : closedPoints X => j x.val) h
    dsimp only at he
    rw [primePoint_image, primePoint_image] at he
    exact Subtype.ext (HeightOneSpectrum.ext (congrArg PrimeSpectrum.asIdeal he))
  · intro x
    have := jacobson_spec_integers K
    let y := j.onClosedPoints x
    have hm : y.val.asIdeal.IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp (mem_closedPoints_iff.mp y.property)
    let w : HeightOneSpectrum (𝓞 K) :=
      ⟨y.val.asIdeal, y.val.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm
        (NumberField.RingOfIntegers.not_isField K)⟩
    let v : places K (Set.range j) := ⟨w, x.val, rfl⟩
    refine ⟨v, Subtype.ext (j.isOpenEmbedding.injective ?_)⟩
    exact primePoint_image K j v

/-- There are no extra closed points. -/
def primeEquiv : U ≃ closedPoints X := Equiv.ofBijective _ (primePoint_bijective K j)

/-- The coefficient field of the chosen point is the actual residue field,
so its Frobenius has exponent one. -/
def primeResidueEquiv : X.residueField (primePoint K j v).val ≃+* κ := by
  let a := primeSource K j v
  let y := IsLocalRing.closedPoint κ
  have := isIso_residueFieldMap_of_isPreimmersion a y
  let e := asIso (a.residueFieldMap y) ≪≫ Scheme.Spec.residueFieldIsoOfField y
  exact e.commRingCatIsoToRingEquiv

include j in
theorem finite_residueField (x : closedPoints X) : Finite (X.residueField x.val) := by
  obtain ⟨v, rfl⟩ := (primePoint_bijective K j).surjective x
  exact Finite.of_equiv _ (primeResidueEquiv K j v).symm.toEquiv

open AlgebraicGeometry.FiniteEtale

theorem primeSource_frobenius [IsIntegral X] {L : Type u} [Field L] [IsSepClosed L]
    (z : Spec (.of L) ⟶ X) :
    let := finite_residueField K j (primePoint K j v)
    fieldPointFrobenius z (primeSource K j v) = closedPointFrobenius z (primePoint K j v) := by
  intro fin
  let b := primeSource K j v
  let a := Scheme.descResidueField (Scheme.stalkClosedPointTo b)
  have h := closedPointFrobenius_of_card z (primePoint K j v) (k := κ) a
    (Nat.card_congr (primeResidueEquiv K j v).toEquiv)
  exact (congrArg (fieldPointFrobenius z (E := κ))
    (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField κ X b).symm).trans h

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
