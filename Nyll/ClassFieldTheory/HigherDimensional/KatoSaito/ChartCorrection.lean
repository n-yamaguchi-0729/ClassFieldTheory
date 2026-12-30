/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.LocalCongruence
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ChartDVR

/-! # Scalar representatives on pointed Nisnevich charts -/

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
variable [IsDedekindDomain R] [IsDomain S]
    (E : Type u) [Field E] [Algebra S E] [IsFractionRing S E]
    [Algebra R E] [IsScalarTower R S E] [Algebra K E] [IsScalarTower R K E]

attribute [local instance] dominant_spec_fraction

local notation "J" => specIdealSheafOrderIso R

open EtaleFundamentalGroups

omit [IsDedekindDomain R] [IsDomain S] in
theorem agreeAt_ker {k : Type u} [Field k] (σ : S →+* k) [(RingHom.ker σ).IsPrime]
    {F : Sheaf (X).smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {s t : F.obj.obj (op V)}
    (h : AgreeAtPoint F (U := V) (⟨RingHom.ker σ, inferInstance⟩ : PrimeSpectrum S) s t) :
    AgreeAt F (Spec.map (CommRingCat.ofHom σ)) s t := by
  let y := Spec.map (CommRingCat.ofHom σ)
  have he : y (IsLocalRing.closedPoint k) =
      (⟨RingHom.ker σ, inferInstance⟩ : PrimeSpectrum S) := by
    rw [Subsingleton.elim (IsLocalRing.closedPoint k) (⊥ : PrimeSpectrum k)]
    rfl
  have h' : AgreeAtPoint F (U := V) (y (IsLocalRing.closedPoint k)) s t := he.symm ▸ h
  change AgreeAt F y s t
  rw [← Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k _ y]
  exact h'.changeField _

variable (I : Ideal R) (hI : I ≠ ⊥)
    (p : Ideal R) [p.IsMaximal] (hp : p ≠ ⊥)
    (σ : S →+* p.ResidueField) (hσ : σ.comp (algebraMap R S) = algebraMap R p.ResidueField)

include E hI hp hσ in
/-- Every local divisor represented by a rational section on a pointed
étale chart agrees there with the divisor of a base-field scalar. -/
theorem exists_scalar_on_chart (s : (rationalUnits η).obj.obj (op V)) :
    ∃ a : Additive Kˣ, AgreeAt (divisorSheaf η (J I)) (Spec.map (CommRingCat.ofHom σ))
      ((principal η (J I)).hom.app (op V) s) (scalarDivisor η (J I) V a) := by
  have : (RingHom.ker σ).IsPrime := RingHom.ker_isPrime σ
  let q := RingHom.ker σ
  let B := Localization.AtPrime q
  let : Algebra B E := localizationAtPrimeToFractionFieldAlgebra (K := E) q
  have : IsScalarTower S B E := localizationAtPrimeToFractionField_isScalarTower q
  have : IsFractionRing B E := localizationAtPrimeToFractionField_isFractionRing q
  obtain ⟨a, b, he, hb⟩ := exists_chart_correction (K := K) I hI p hp σ hσ
    (fibreUnitsEquiv R S K E s).toMul
  let t := rationalSection η V (Additive.ofMul a)
  have h : (fibreUnitsEquiv R S K E (s - t)).toMul.val = algebraMap B E b.val := by
    apply ((fibreUnitsEquiv R S K E t).toMul.isUnit).mul_right_cancel
    rw [← Units.val_mul, ← toMul_add, ← map_add, sub_add_cancel]
    exact he.trans (by rw [mul_comm, show (fibreUnitsEquiv R S K E t).toMul.val =
      algebraMap K E a.val from fibreUnitsEquiv_scalar R S K E (Additive.ofMul a)])
  have hz := principal_agreeAtPoint_zero_of_local R S K E I (s - t)
    ⟨q, inferInstance⟩ b h hb
  rw [map_sub] at hz
  refine ⟨Additive.ofMul a, AgreeAt.sub_eq_zero_iff.mp ?_⟩
  exact agreeAt_ker R S σ hz

include E hI hp hσ in
/-- If a scalar becomes a congruence unit on the chart, it is a
congruence unit in the local ring of the base. -/
theorem local_unit_of_scalar_zero
    [Algebra (Localization.AtPrime p) K] [IsScalarTower R (Localization.AtPrime p) K]
    [IsFractionRing (Localization.AtPrime p) K]
    (a : Additive Kˣ) (ha : scalarDivisor η (J I) V a = 0) :
    ∃ c : (Localization.AtPrime p)ˣ,
      algebraMap (Localization.AtPrime p) K c.val = a.toMul.val ∧
      c.val - 1 ∈ I.map (algebraMap R (Localization.AtPrime p)) := by
  have : (RingHom.ker σ).IsPrime := RingHom.ker_isPrime σ
  have : (RingHom.ker σ).LiesOver p := ker_liesOver σ hσ
  obtain ⟨b, he, hb⟩ := exists_unit_of_principal_eq_zero_chart R S K E I
    (rationalSection η V a) ha
  rw [fibreUnitsEquiv_scalar] at he
  exact exists_local_unit_of_chart I hI p hp (RingHom.ker σ) a.toMul b he hb

end HigherDimensionalClassFieldTheory.KatoSaito.Affine
