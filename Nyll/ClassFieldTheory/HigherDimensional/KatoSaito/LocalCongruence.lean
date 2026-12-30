/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ChartFractions
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Ideal

/-! # Passing between local congruence units and étale sections -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Affine

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S]

local notation "X" => Spec (CommRingCat.of R)
local notation "V" => chart R S
local notation "ι" => CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of S)))

variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap R K))
variable [IsDomain R] [IsDomain S]
    (E : Type u) [Field E] [Algebra S E] [IsFractionRing S E]
    [Algebra R E] [IsScalarTower R S E] [Algebra K E] [IsScalarTower R K E]

attribute [local instance] dominant_spec_fraction

local notation "J" => specIdealSheafOrderIso R

omit [IsDomain S] in
/-- Clearing denominators in the difference from one produces
a numerator and a denominator that are units at the point and are
congruent already in the original ring. -/
theorem exists_fraction_of_congruence_unit (I q : Ideal S) [q.IsPrime]
    {B : Type u} [CommRing B] [Algebra S B] [IsLocalization.AtPrime B q]
    (t : Bˣ) (ht : t.val - 1 ∈ I.map (algebraMap S B)) :
    ∃ a b : S, a * b ∉ q ∧ a - b ∈ I ∧ t.val * algebraMap S B b = algebraMap S B a := by
  obtain ⟨⟨c, d⟩, hd⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl B).mp ht
  have he : t.val * algebraMap S B d.val = algebraMap S B (c.val + d.val) := by
    change (t.val - 1) * algebraMap S B d.val = algebraMap S B c.val at hd
    rw [sub_mul, one_mul] at hd
    rw [map_add, ← hd, sub_add_cancel]
  refine ⟨c.val + d.val, d.val, ?_, (add_sub_cancel_right c.val d.val).symm ▸ c.property, he⟩
  apply (IsLocalization.AtPrime.isUnit_to_map_iff B q _).mp
  have hu := IsLocalization.map_units B d
  rw [map_mul, ← he]
  exact (t.isUnit.mul hu).mul hu

/-- Vanishing at a prime can be checked in the local ring of an
integral affine étale neighbourhood. -/
theorem principal_agreeAtPoint_zero_of_local (I : Ideal R)
    (s : (rationalUnits η).obj.obj (op V)) (z : PrimeSpectrum S)
    {B : Type u} [CommRing B] [Algebra S B] [IsLocalization.AtPrime B z.asIdeal]
    [Algebra B E] [IsScalarTower S B E] (t : Bˣ)
    (he : (fibreUnitsEquiv R S K E s).toMul.val = algebraMap B E t.val)
    (ht : t.val - 1 ∈ (I.map (algebraMap R S)).map (algebraMap S B)) :
    AgreeAtPoint (divisorSheaf η (J I)) z ((principal η (J I)).hom.app (op V) s) 0 := by
  obtain ⟨a, b, hn, hm, h⟩ := exists_fraction_of_congruence_unit S _ z.asIdeal t ht
  apply principal_agreeAtPoint_chart R S K E I s a b z hn hm
  rw [he, IsScalarTower.algebraMap_apply S B E b, IsScalarTower.algebraMap_apply S B E a,
    ← map_mul, h]

end HigherDimensionalClassFieldTheory.KatoSaito.Affine
