/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ReciprocityIntegers
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalModel
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianCompletion

/-! # The class field theory triangle for an open arithmetic curve -/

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

open Wiesend.Mixed

variable (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    [QuasiCompact p] [IsSeparated p]

/-- The map from the mixed-dimensional presentation, with full local fields. -/
def horizontalClass : Wiesend.Mixed.Classes p →ₜ+ classGroup V 1 :=
  (integerClass K j).comp ⟨(horizontalEquiv K j p).toAddEquiv.toAddMonoidHom,
    (horizontalEquiv K j p).continuous⟩

/-- The map from the henselian presentation. -/
def horizontalHenselianClass : HenselianClasses p →ₜ+ classGroup V 1 :=
  (horizontalClass K j p).comp ⟨henselianInclusion p, continuous_henselianInclusion p⟩

theorem isQuotientMap_horizontalClass : Topology.IsQuotientMap (horizontalClass K j p) :=
  (isQuotientMap_integerClass K j).comp (horizontalEquiv K j p).toHomeomorph.isQuotientMap

theorem dense_horizontalHenselianClass : DenseRange (horizontalHenselianClass K j p) :=
  (isQuotientMap_horizontalClass K j p).surjective.denseRange.comp
    (dense_henselianInclusion p) (horizontalClass K j p).continuous

theorem horizontalClass_cycles (a : ZeroCycle X) :
    horizontalClass K j p (Wiesend.Mixed.cycles p a) =
      integerClass K j (Wiesend.Arithmetic.cycles K j a) :=
  congrArg (integerClass K j) (horizontalEquiv_cycles K j p a)

theorem horizontalHenselianClass_cycles (a : ZeroCycle X) :
    horizontalHenselianClass K j p (henselianCycles p a) =
      integerClass K j (Wiesend.Arithmetic.cycles K j a) := by
  change horizontalClass K j p (henselianInclusion p _) = _
  rw [henselianInclusion_cycles, horizontalClass_cycles]

variable {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ X)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => curveReciprocity K j z
local notation "R" => MonoidHom.range (curveSign K j z)

theorem integerSignReciprocity_horizontalClass (a : Wiesend.Mixed.Classes p) :
    (integerSignReciprocity K j z (horizontalClass K j p a)).toMul =
      QuotientGroup.mk (Wiesend.Mixed.reciprocity p z a).toMul := by
  change (integerSignReciprocity K j z (integerClass K j (horizontalEquiv K j p a))).toMul = _
  rw [integerSignReciprocity_class, horizontalEquiv_reciprocity]

variable [NumberField.IsTotallyComplex K]

theorem integerReciprocity_horizontalClass (a : Wiesend.Mixed.Classes p) :
    integerReciprocity K j z (horizontalClass K j p a) = Wiesend.Mixed.reciprocity p z a := by
  apply Additive.toMul.injective
  exact (integerReciprocity_class K j z (horizontalEquiv K j p a)).trans
    (horizontalEquiv_reciprocity K j p z a)

theorem integerReciprocity_horizontalHenselianClass (a : HenselianClasses p) :
    integerReciprocity K j z (horizontalHenselianClass K j p a) = henselianReciprocity p z a :=
  integerReciprocity_horizontalClass K j p z (henselianInclusion p a)

include z in
theorem horizontalClass_ker :
    (horizontalClass K j p).toAddMonoidHom.ker =
      AddSubgroup.connectedComponentOfZero (Wiesend.Mixed.Classes p) := by
  rw [← (arithmeticSequence_horizontal K j p z).kernel]
  ext a
  change horizontalClass K j p a = 0 ↔ Wiesend.Mixed.reciprocity p z a = 0
  rw [← (integerReciprocity K j z).injective.eq_iff, map_zero,
    integerReciprocity_horizontalClass]

/-- Kato–Saito classes are exactly Wiesend classes modulo the connected component. -/
def componentCohomologyEquiv (z : Spec (.of L) ⟶ X) :
    (Wiesend.Mixed.Classes p ⧸
      AddSubgroup.connectedComponentOfZero (Wiesend.Mixed.Classes p)) ≃ₜ+ classGroup V 1 :=
  (arithmeticSequence_horizontal K j p z).componentEquiv.trans (integerReciprocity K j z).symm

theorem componentCohomologyEquiv_mk (a : Wiesend.Mixed.Classes p) :
    componentCohomologyEquiv K j p z (QuotientAddGroup.mk a) = horizontalClass K j p a :=
  (integerReciprocity K j z).symm_apply_eq.mpr (integerReciprocity_horizontalClass K j p z a).symm

end HigherDimensionalClassFieldTheory.KatoSaito
