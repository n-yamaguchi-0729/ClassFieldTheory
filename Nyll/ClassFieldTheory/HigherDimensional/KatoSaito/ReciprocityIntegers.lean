/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ComparisonRayLimit
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitReal

/-! # The reciprocity isomorphism for open arithmetic curves

For arbitrary number fields finite ideals recover the Galois group modulo
real signs. For totally imaginary fields no quotient is necessary. -/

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

/-- The class of an idèle in the full cohomological limit. -/
def integerClass : Additive C →ₜ+ classGroup V 1 where
  toAddMonoidHom := (E).toAddEquiv.toAddMonoidHom.comp
    (modulusLimitReduction K U).toMonoidHom.toAdditive
  continuous_toFun := (E).continuous.comp (modulusLimitReduction K U).continuous

theorem integerClass_apply (x : Additive C) :
    integerClass K j x = E (Additive.ofMul (modulusLimitReduction K U x.toMul)) := rfl

theorem projection_integerClass (I : BI) (x : Additive C) :
    projection V 1 (M I) (integerClass K j x) =
      arithmeticEquiv K I.val I.property.1
        (Additive.ofMul (modulusReduction K U I.val I.property.1 I.property.2 x.toMul)) :=
  projection_arithmeticLimitEquiv K V (Set.range_nonempty j) I _

theorem isQuotientMap_integerClass : Topology.IsQuotientMap (integerClass K j) :=
  (E).toHomeomorph.isQuotientMap.comp (isQuotientMap_modulusLimitReduction K j
    (X.algClosedPointHom (Classical.arbitrary X)))

variable {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ X)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => curveReciprocity K j z
local notation "R" => MonoidHom.range (curveSign K j z)

/-- Real-place correction for the projective limit indexed by finite ideals. -/
def integerSignReciprocity : classGroup V 1 ≃ₜ+ Additive (Π ⧸ R) :=
  let e := (modulusLimitSignQuotientEquiv K j z).symm
  (E).symm.trans ⟨e.toMulEquiv.toAdditive, e.continuous, e.symm.continuous⟩

theorem integerSignReciprocity_class (x : Additive C) :
    (integerSignReciprocity K j z (integerClass K j x)).toMul = QuotientGroup.mk (ρ x.toMul) := by
  change (modulusLimitSignQuotientEquiv K j z).symm
    ((E).symm (integerClass K j x)).toMul = _
  rw [integerClass_apply, ContinuousAddEquiv.symm_apply_apply]
  exact modulusLimitSignQuotientEquiv_symm_reduction K j z x.toMul

theorem integerSignReciprocity_symm_frobenius (x : closedPoints X) :
    let := finite_residueField K j x
    (integerSignReciprocity K j z).symm
        (Additive.ofMul (QuotientGroup.mk (closedPointFrobenius z x))) =
      integerClass K j (Wiesend.Arithmetic.cycles K j (ZeroCycle.point x)) := by
  intro
  apply (integerSignReciprocity K j z).symm_apply_eq.mpr
  apply Additive.toMul.injective
  rw [integerSignReciprocity_class, curveReciprocity_point]
  rfl

variable [NumberField.IsTotallyComplex K]

/-- Kato–Saito reciprocity over the ring of integers of a totally imaginary field. -/
def integerReciprocity : classGroup V 1 ≃ₜ+ Additive Π :=
  let e := (modulusLimitEquiv K j z).symm
  (E).symm.trans ⟨e.toMulEquiv.toAdditive, e.continuous, e.symm.continuous⟩

theorem integerReciprocity_class (x : Additive C) :
    (integerReciprocity K j z (integerClass K j x)).toMul = ρ x.toMul := by
  change (modulusLimitEquiv K j z).symm ((E).symm (integerClass K j x)).toMul = _
  rw [integerClass_apply, ContinuousAddEquiv.symm_apply_apply]
  exact modulusLimitEquiv_symm_reduction K j z x.toMul

theorem integerReciprocity_symm_frobenius (x : closedPoints X) :
    let := finite_residueField K j x
    (integerReciprocity K j z).symm (Additive.ofMul (closedPointFrobenius z x)) =
      integerClass K j (Wiesend.Arithmetic.cycles K j (ZeroCycle.point x)) := by
  intro
  apply (integerReciprocity K j z).symm_apply_eq.mpr
  apply Additive.toMul.injective
  rw [integerReciprocity_class, curveReciprocity_point]
  rfl

end HigherDimensionalClassFieldTheory.KatoSaito
