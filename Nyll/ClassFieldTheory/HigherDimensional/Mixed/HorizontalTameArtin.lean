/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalTame
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.RelativeSequence
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.RayFields

/-! # Arithmetic tame fundamental groups and actual ray class fields -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian RayClass

variable (K : Type u) [Field K] [NumberField K]
    {X : Scheme.{u}} [IsIntegral X] (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "U" => Arithmetic.places K (Set.range j)
local notation "C" => Arithmetic.Classes K U
local notation "H" => Arithmetic.wildUnits K U
local notation "N" => Arithmetic.tameModulus K U (Arithmetic.finite_missing_places K j)
local notation "D" => AddSubgroup.connectedComponentOfZero (TameClasses p)
local notation "q" => relativeQuotient p p

open GlobalClassFieldTheory.GlobalClassFields GlobalClassFieldTheory.Reciprocity
open AlgebraicGeometry.FiniteEtale

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)

local notation "Π" => RelativeAbelian p p z
local notation "r" => relativeReciprocity p p z
local notation "F" => rayClassField K N
local notation "m" => Modulus.finitePart (IdeleGroup.modulusOfFinset
  (Set.Finite.toFinset (Arithmetic.finite_missing_places K j)))

/-- The relative tame abelian fundamental group at the integer base in
the coordinates of the ray group with reduced finite part. -/
def horizontalTameAbelianEquiv : Π ≃ₜ+ Additive (RayClassGroup N) :=
  ((arithmeticSequence_horizontal K j p z).relative p).componentEquiv.symm.trans
    (horizontalTameRayEquiv K j p)

@[simp]
theorem horizontalTameAbelianEquiv_idele (a : IdeleClassGroup K) :
    horizontalTameAbelianEquiv K j p z (r (q (fromNumberIdeleClass K j p a))) =
      Additive.ofMul (QuotientGroup.mk a) := by
  rw [horizontalTameAbelianEquiv, ContinuousAddEquiv.trans_apply,
    RelativeSequence.componentEquiv_symm_reciprocity, horizontalTameRayEquiv_idele]

/-- Arithmetic Artin identification with the Galois group of the
actual reduced narrow ray class field. -/
def horizontalTameGaloisEquiv : Π ≃ₜ+ Additive Gal(F/K) :=
  let e := Arithmetic.rayArtinEquiv K m
  (horizontalTameAbelianEquiv K j p z).trans
    ⟨e.toMulEquiv.toAdditive, e.continuous, e.symm.continuous⟩

theorem horizontalTameGaloisEquiv_idele (a : IdeleClassGroup K) :
    horizontalTameGaloisEquiv K j p z (r (q (fromNumberIdeleClass K j p a))) =
      Additive.ofMul (arithmeticGlobalNormResidueMonoidHom K F a) := by
  rw [horizontalTameGaloisEquiv, ContinuousAddEquiv.trans_apply, horizontalTameAbelianEquiv_idele]
  exact congrArg Additive.ofMul (Arithmetic.rayArtinEquiv_mk K m a)

/-- Compute an inverse image using an idèle class with the specified
arithmetic Artin symbol. -/
theorem horizontalTameGaloisEquiv_symm_artin (a : IdeleClassGroup K) :
    (horizontalTameGaloisEquiv K j p z).symm
      (Additive.ofMul (arithmeticGlobalNormResidueMonoidHom K F a)) =
      r (q (fromNumberIdeleClass K j p a)) :=
  (horizontalTameGaloisEquiv K j p z).symm_apply_eq.mpr
    (horizontalTameGaloisEquiv_idele K j p z a).symm

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
