/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ArithmeticInteriorPoint
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ReciprocityIntegers
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusPrime

/-! # Interior cycles on open subschemes of a number ring -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory IsDedekindDomain ProCGroups.InverseSystems
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.KatoSaito

open Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open AlgebraicGeometry.FiniteEtale TopologicalSpace

variable {X : Scheme.{u}} [IsIntegral X] (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]

local notation "V" => Scheme.Hom.opensRange j
local notation "U" => places K (Set.range j)
local notation "E" => arithmeticLimitEquiv K V (Set.range_nonempty j)
local notation "C" => Wiesend.Arithmetic.Classes K U
local notation "BI" => BoundaryIdeal K U
local notation "M" => boundaryIdealOrderIso K V (Set.range_nonempty j)

attribute [local instance] jacobson_spec_integers
attribute [local instance] IsNormalIntegral.isNormal

local notation "g" => Scheme.Hom.isoOpensRange j

theorem projection_integerClass_prime (I : BI) (v : U) :
    let _ := LocallyOfFiniteType.jacobsonSpace j.opensRange.ι
    projection V 1 (M I) (integerClass K j
      (Wiesend.Arithmetic.cycles K j (ZeroCycle.point (primePoint K j v)))) =
    interiorCycle (curvePointDegree (integer_height K)) (M I)
      (ZeroCycle.point ((g).hom.onClosedPoints (primePoint K j v))) := by
  intro ho
  let u := (g).hom.onClosedPoints (primePoint K j v)
  have he : (V).ι u.val =
      (⟨v.val.asIdeal, v.val.isPrime⟩ : PrimeSpectrum (𝓞 K)) := by
    change ((g).hom ≫ (V).ι) (primePoint K j v).val = _
    rw [Scheme.Hom.isoOpensRange_hom_ι]
    exact primePoint_image K j v
  obtain ⟨a, ha, h⟩ := exists_modulusDivisor_prime K I.val v.val
  rw [cycles_prime, projection_integerClass, toMul_ofMul,
    modulusReduction_idele, h, arithmeticEquiv_modulusPoint K (Set.range_nonempty j) I u v.val he,
    ha, one_smul]

/-- The arithmetic idèle construction and the coniveau construction
agree on zero cycles at all finite moduli simultaneously. -/
theorem integerClass_cycles_eq :
    let _ := LocallyOfFiniteType.jacobsonSpace j.opensRange.ι
    (integerClass K j).toAddMonoidHom.comp (Wiesend.Arithmetic.cycles K j) =
      (interiorCycleLimit (curvePointDegree (integer_height K))).comp (ZeroCycle.push (g).hom) := by
  intro ho
  apply ZeroCycle.hom_ext
  intro x
  obtain ⟨v, rfl⟩ := (primePoint_bijective K j).surjective x
  apply classGroup_ext
  intro J
  obtain ⟨I, rfl⟩ := (M).surjective J
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ZeroCycle.push_point,
    Stacks.Chow.residueDegree_eq_one_of_isPreimmersion, one_smul,
    projection_interiorCycleLimit]
  exact projection_integerClass_prime K j I v

end HigherDimensionalClassFieldTheory.KatoSaito
