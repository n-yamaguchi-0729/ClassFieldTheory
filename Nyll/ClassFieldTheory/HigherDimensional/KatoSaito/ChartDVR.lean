/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ChartResidue
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Smooth.Flat
public import Nyll.SchemeTheory.RingTheory.Etale.UnramifiedDedekind
public import Nyll.SchemeTheory.RingTheory.Localization.Fraction.FieldLocalization
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusDVR

/-! # Pointed étale charts and congruence subgroups of fraction fields -/

@[expose] public section

noncomputable section

universe u

open EtaleFundamentalGroups IsLocalRing
open HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

namespace HigherDimensionalClassFieldTheory.KatoSaito.Affine

variable {R S K E : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Field K] [Field E] [Algebra R K] [Algebra S E] [Algebra R E] [IsScalarTower R S E]
    [Algebra K E] [IsScalarTower R K E]

theorem local_fraction_square (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
    [Algebra (Localization.AtPrime p) K] [IsScalarTower R (Localization.AtPrime p) K]
    [Algebra (Localization.AtPrime q) E] [IsScalarTower S (Localization.AtPrime q) E]
    (z : Localization.AtPrime p) :
    algebraMap K E (algebraMap (Localization.AtPrime p) K z) =
      algebraMap (Localization.AtPrime q) E
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime q) z) := by
  apply RingHom.congr_fun (f := (algebraMap K E).comp (algebraMap (Localization.AtPrime p) K))
    (g := (algebraMap (Localization.AtPrime q) E).comp
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))) _ z
  apply IsLocalization.ringHom_ext p.primeCompl
  rw [RingHom.comp_assoc, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq,
    ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq,
    IsScalarTower.algebraMap_eq R S (Localization.AtPrime q), ← RingHom.comp_assoc,
    ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

theorem map_ideal_local_square (I p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)] :
    (I.map (algebraMap R (Localization.AtPrime p))).map
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) =
      (I.map (algebraMap R S)).map (algebraMap S (Localization.AtPrime q)) := by
  rw [Ideal.map_map, Ideal.map_map, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

variable [IsDedekindDomain R] [IsDomain S] [Algebra.Etale R S]
    [IsFractionRing R K] [IsFractionRing S E]

omit [IsFractionRing S E] in
/-- The residue class of every fraction upstairs, modulo the local
congruence group, comes from a downstairs fraction. -/
theorem exists_chart_correction (I : Ideal R) (hI : I ≠ ⊥)
    (p : Ideal R) [p.IsMaximal] (hp : p ≠ ⊥)
    (σ : S →+* p.ResidueField) (hσ : σ.comp (algebraMap R S) = algebraMap R p.ResidueField)
    [(RingHom.ker σ).IsPrime] [Algebra (Localization.AtPrime (RingHom.ker σ)) E]
    [IsScalarTower S (Localization.AtPrime (RingHom.ker σ)) E]
    [IsFractionRing (Localization.AtPrime (RingHom.ker σ)) E] (t : Eˣ) :
    ∃ a : Kˣ, ∃ b : (Localization.AtPrime (RingHom.ker σ))ˣ,
      t.val = algebraMap K E a.val * algebraMap (Localization.AtPrime (RingHom.ker σ)) E b.val ∧
      b.val - 1 ∈ (I.map (algebraMap R S)).map (algebraMap S
        (Localization.AtPrime (RingHom.ker σ))) := by
  let q := RingHom.ker σ
  let A := Localization.AtPrime p
  let B := Localization.AtPrime q
  have : q.LiesOver p := ker_liesOver σ hσ
  have : IsDedekindDomain S := IsDedekindDomain.of_essFiniteType_formallyUnramified R S
  have hq := Ideal.ne_bot_of_liesOver_of_ne_bot hp q
  have : IsDiscreteValuationRing A :=
    isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mp inferInstance |>.2 p hp _
  have : IsDiscreteValuationRing B :=
    isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mp inferInstance |>.2 q hq _
  let : Algebra A B := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap A B) :=
    Localization.isLocalHom_localRingHom p q (algebraMap R S) Ideal.LiesOver.over
  let : Algebra A K := localizationAtPrimeToFractionFieldAlgebra (K := K) p
  have : IsScalarTower R A K := localizationAtPrimeToFractionField_isScalarTower p
  have : IsFractionRing A K := localizationAtPrimeToFractionField_isFractionRing p
  rw [← map_ideal_local_square I p q]
  exact exists_fraction_mul_congruent (algebraMap A B) (algebraMap K E)
    (local_fraction_square p q) (chart_map_maximalIdeal q) (chart_residue_surjective σ hσ)
    _ (Ideal.map_ne_bot_of_ne_bot hI) t

omit [Algebra.Etale R S] [IsFractionRing R K] in
/-- A fraction on the base that becomes a congruence unit on a chart
is already a congruence unit in the localization of the base. -/
theorem exists_local_unit_of_chart (I : Ideal R) (hI : I ≠ ⊥)
    (p : Ideal R) [p.IsPrime] (hp : p ≠ ⊥)
    (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    [Algebra (Localization.AtPrime p) K] [IsScalarTower R (Localization.AtPrime p) K]
    [IsFractionRing (Localization.AtPrime p) K]
    (a : Kˣ) (b : Sˣ) (he : algebraMap K E a.val = algebraMap S E b.val)
    (hb : b.val - 1 ∈ I.map (algebraMap R S)) :
    ∃ c : (Localization.AtPrime p)ˣ,
      algebraMap (Localization.AtPrime p) K c.val = a.val ∧
      c.val - 1 ∈ I.map (algebraMap R (Localization.AtPrime p)) := by
  let A := Localization.AtPrime p
  let B := Localization.AtPrime q
  have : IsDiscreteValuationRing A :=
    isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mp inferInstance |>.2 p hp _
  let : Algebra A B := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap A B) :=
    Localization.isLocalHom_localRingHom p q (algebraMap R S) Ideal.LiesOver.over
  let : Algebra B E := localizationAtPrimeToFractionFieldAlgebra (K := E) q
  have : IsScalarTower S B E := localizationAtPrimeToFractionField_isScalarTower q
  have : IsFractionRing B E := localizationAtPrimeToFractionField_isFractionRing q
  refine exists_congruent_of_map (algebraMap A B) (algebraMap K E)
    (local_fraction_square p q) _ (Ideal.map_ne_bot_of_ne_bot hI) a
    (Units.map (algebraMap S B).toMonoidHom b) ?_ ?_
  · exact he.trans (IsScalarTower.algebraMap_apply S B E b.val)
  · rw [map_ideal_local_square]
    have h := Ideal.mem_map_of_mem (algebraMap S B) hb
    rw [map_sub, map_one] at h
    exact h

end HigherDimensionalClassFieldTheory.KatoSaito.Affine
