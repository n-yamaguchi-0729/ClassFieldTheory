/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ComparisonWiesend

/-! # Generation at each level and the henselian comparison in dimension one -/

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

open LocalClassFieldTheory

theorem projection_integerClass_surjective (I : Modulus V) :
    Function.Surjective ((projection V 1 I).comp (integerClass K j).toAddMonoidHom) := by
  obtain ⟨J, rfl⟩ := (M).surjective I
  intro a
  obtain ⟨x, rfl⟩ := (arithmeticEquiv K J.val J.property.1).surjective a
  obtain ⟨b, hb⟩ := (isQuotientMap_modulusReduction K U J.val J.property.1 J.property.2).surjective
    x.toMul
  exact ⟨Additive.ofMul b, (projection_integerClass K j J (Additive.ofMul b)).trans
    (congrArg (arithmeticEquiv K J.val J.property.1) (congrArg Additive.ofMul hb))⟩

theorem projection_integer_surjective (I : Modulus V) :
    Function.Surjective (projection V 1 I) := by
  intro a
  obtain ⟨b, hb⟩ := projection_integerClass_surjective K j I a
  exact ⟨integerClass K j b, hb⟩

/-- At every ideal the map from henselian classes is onto. -/
theorem projection_horizontalHenselian_surjective (I : Modulus V) :
    Function.Surjective ((projection V 1 I).comp (horizontalHenselianClass K j p).toAddMonoidHom) :=
  denseRange_discrete.mp ((projection_integer_surjective K j I).denseRange.comp
    (dense_horizontalHenselianClass K j p) (continuous_projection V 1 I))

/-- Cycle classes at a fixed ideal, defined via the arithmetic divisor comparison. -/
def horizontalCycle (I : Modulus V) : ZeroCycle X →+ Classes I.val 1 :=
  (projection V 1 I).comp
    ((integerClass K j).toAddMonoidHom.comp (Wiesend.Arithmetic.cycles K j))

theorem horizontalCycle_transition {I J : Modulus V} (e : I ≤ J) (a : ZeroCycle X) :
    transition (I := I.val) (J := J.val) e 1 (horizontalCycle K j I a) =
      horizontalCycle K j J a :=
  transition_projection V 1 (I := I) (J := J) e
    (integerClass K j (Wiesend.Arithmetic.cycles K j a))

theorem horizontalCycle_surjective (I : Modulus V) :
    Function.Surjective (horizontalCycle K j I) := by
  let q := (projection V 1 I).comp (integerClass K j).toAddMonoidHom
  have hq : Continuous q := (continuous_projection V 1 I).comp (integerClass K j).continuous
  exact denseRange_discrete.mp ((projection_integerClass_surjective K j I).denseRange.comp
    (Wiesend.Arithmetic.cycles_dense K j) hq)

variable {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ X)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => curveReciprocity K j z
local notation "R" => MonoidHom.range (curveSign K j z)

variable [NumberField.IsTotallyComplex K]

local notation "Ĥ" => TopologicalProfiniteCompletion (Multiplicative (HenselianClasses p))
local notation "η" => topologicalProfiniteCompletionMap (Multiplicative (HenselianClasses p))

/-- The henselian profinite completion is the cohomological class group. -/
def henselianCohomologyEquiv : Additive Ĥ ≃ₜ+ classGroup V 1 :=
  let e := (arithmeticSequence_horizontal K j p z).henselianProfiniteEquiv
  let u : Additive Ĥ ≃ₜ+ Additive Π :=
    ⟨e.toMulEquiv.toAdditive, e.continuous, e.symm.continuous⟩
  u.trans (integerReciprocity K j z).symm

theorem henselianCohomologyEquiv_apply (a : HenselianClasses p) :
    henselianCohomologyEquiv K j p z (Additive.ofMul (η (Multiplicative.ofAdd a))) =
      horizontalHenselianClass K j p a := by
  apply (integerReciprocity K j z).symm_apply_eq.mpr
  rw [integerReciprocity_horizontalHenselianClass]
  exact congrArg Additive.ofMul
    ((arithmeticSequence_horizontal K j p z).henselianProfiniteEquiv_apply a)

end HigherDimensionalClassFieldTheory.KatoSaito
