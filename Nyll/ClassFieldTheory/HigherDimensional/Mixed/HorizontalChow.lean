/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveChow
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Hilbert

/-! # Arithmetic zero-cycles, ideal classes and the small Hilbert class field -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open IsDedekindDomain RayClass
open GlobalClassFieldTheory.GlobalClassFields GlobalClassFieldTheory.Reciprocity

section Places

variable (K : Type u) [Field K] [NumberField K] (U : Set (HeightOneSpectrum (𝓞 K)))
    (hu : U = Set.univ)

local notation "D" => Subgroup.toAddSubgroup (Arithmetic.boundaryClasses K U)
local notation "A" => Additive (Arithmetic.Classes K U)

/-- The discrete idèle quotient for the full set of finite places,
with the set kept explicit for transport along a model. -/
def fullBoundaryEquiv : (A ⧸ D) ≃+ Additive (ClassGroup (𝓞 K)) := by
  subst U
  refine QuotientAddGroup.liftEquiv _ (φ := (Arithmetic.toOrdinary K).toAdditive)
    (fun a => ?_) ?_
  · obtain ⟨b, hb⟩ := Arithmetic.surjective_toOrdinary K a.toMul
    exact ⟨Additive.ofMul b, congrArg Additive.ofMul hb⟩
  · rw [Arithmetic.boundaryClasses_univ, ← Arithmetic.toOrdinary_ker]
    rfl

@[simp]
theorem fullBoundaryEquiv_mk (a : IdeleGroup K) :
    fullBoundaryEquiv K U hu
      (QuotientAddGroup.mk (Additive.ofMul (Arithmetic.fromIdele K U a))) =
        Additive.ofMul (IdeleGroup.idealClass a) := by
  subst U
  exact congrArg Additive.ofMul (Arithmetic.toOrdinary_fromIdele K a)

end Places

variable (K : Type u) [Field K] [NumberField K]
    {X : Scheme.{u}} [IsIntegral X] (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper p]

local notation "U" => Arithmetic.places K (Set.range j)
local notation "m" => CurveModel.horizontal K j

include p in
theorem places_eq_univ_of_proper : U = Set.univ :=
  Set.eq_univ_of_forall fun _ => (surjective_numberRing_of_proper K j p).surj _

/-- On a proper normal horizontal curve the ordinary Chow group is
canonically the ordinary ideal class group of its function field. -/
def horizontalClassGroupEquiv : IntegerChowZero p ≃+ Additive (ClassGroup (𝓞 K)) :=
  (curveChowEquiv p m).symm.trans (fullBoundaryEquiv K U (places_eq_univ_of_proper K j p))

local notation "c" => horizontalClassGroupEquiv K j p
local notation "Z" => toChowZero p

@[simp]
theorem horizontalClassGroupEquiv_idele (a : IdeleGroup K) :
    c (Z (fromNumberIdeleClass K j p (IdeleGroup.toStandardClass K a))) =
      Additive.ofMul (IdeleGroup.idealClass a) := by
  let b : (m).Group := Additive.ofMul (Arithmetic.fromIdele K U a)
  change c (curveChowEquiv p m (QuotientAddGroup.mk b)) = _
  let e := fullBoundaryEquiv K U (places_eq_univ_of_proper K j p)
  exact (congrArg e ((curveChowEquiv p m).symm_apply_apply (QuotientAddGroup.mk b))).trans
    (fullBoundaryEquiv_mk K U (places_eq_univ_of_proper K j p) a)

@[simp]
theorem horizontalClassGroupEquiv_symm_idealClass (a : IdeleGroup K) :
    (c).symm (Additive.ofMul (IdeleGroup.idealClass a)) =
      Z (fromNumberIdeleClass K j p (IdeleGroup.toStandardClass K a)) :=
  (c).symm_apply_eq.mpr (horizontalClassGroupEquiv_idele K j p a).symm

theorem chowClassOf_prime (v : U) :
    IntegerChowZero.classOf p (ZeroCycle.point (Arithmetic.primePoint K j v)) =
      Z (fromNumberIdeleClass K j p
        (IdeleGroup.toStandardClass K (IdeleGroup.finitePrimeIdele v.val))) := by
  rw [← toChowZero_cycles, fromNumberIdeleClass]
  apply congrArg (toChowZero p)
  rw [← horizontalEquiv_symm_cycles K j p, Arithmetic.cycles_prime]
  rfl

/-- A closed point gives the class of the corresponding prime ideal. -/
theorem horizontalClassGroupEquiv_point (v : U) :
    c (IntegerChowZero.classOf p (ZeroCycle.point (Arithmetic.primePoint K j v))) =
      Additive.ofMul (ClassGroup.mk K
        (ClassFieldTheory.finitePrimeFractionalIdeal v.val)) := by
  rw [chowClassOf_prime, horizontalClassGroupEquiv_idele, IdeleGroup.idealClass_finitePrimeIdele]

/-- The unramified extension in which all real places split. -/
def horizontalHilbertEquiv :
    IntegerChowZero p ≃+ Additive (Gal(smallHilbertClassField K/K)) :=
  (c).trans
    (arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal (K := K)).symm.toAdditive

theorem horizontalHilbertEquiv_idele (a : IdeleGroup K) :
    horizontalHilbertEquiv K j p
      (Z (fromNumberIdeleClass K j p (IdeleGroup.toStandardClass K a))) =
      Additive.ofMul (arithmeticGlobalNormResidueMonoidHom K (smallHilbertClassField K)
        (IdeleGroup.toStandardClass K a)) := by
  rw [horizontalHilbertEquiv, AddEquiv.trans_apply, horizontalClassGroupEquiv_idele]
  apply Additive.toMul.injective
  exact (arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal
    (K := K)).symm_apply_eq.mpr
    (arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal_idele a).symm

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
