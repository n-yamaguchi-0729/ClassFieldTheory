/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusReciprocity

/-! # Testing Artin and Frobenius equality with one sequence of finite quotients

For a fixed compactification it suffices to use powers of the ideal of
the reduced boundary. In particular, distinct Artin symbols can be
separated by a finite cycle quotient without choosing a Galois cover.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito ProCGroups.Abelian ProCGroups.InverseSystems
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete
attribute [local instance] instAddCommGroupAddInverseLimit

variable {X : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

open scoped HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

local notation "Q" => modulusFamily q p
local notation "S" => modulusSystem q p

theorem modulusClass_eq_iff (a b : ZeroCycle U.toScheme) :
    (Q).classOf a = (Q).classOf b ↔ ∀ I : Modulus U, a - b ∈ modulusRelations q p I := by
  have h (I : Modulus U) :
      (S).projection (OrderDual.toDual I) ((Q).classOf a) =
        (S).projection (OrderDual.toDual I) ((Q).classOf b) ↔
          a - b ∈ modulusRelations q p I := by
    rw [CycleFamily.projection_classOf, CycleFamily.projection_classOf, ← sub_eq_zero,
      ← map_sub, ← AddMonoidHom.mem_ker, modulusFamily_ker]
    rfl
  exact ⟨fun e I => (h I).mp (congrArg _ e),
    fun e => (S).ext fun i => (h (OrderDual.ofDual i)).mpr (e _)⟩

variable [IsIntegral U.toScheme] [IsDominant p]
    {F : Type v} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (e : F →+* U.toScheme.functionField) (hU : IsRegular U.toScheme)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ U.toScheme)

include e hU in
/-- Arithmetic Artin symbols agree exactly when the cycles agree at
every common modulus on the chosen compactification. -/
theorem artin_eq_iff_modulus (a b : ZeroCycle U.toScheme) :
    artin p z a = artin p z b ↔ ∀ I : Modulus U, a - b ∈ modulusRelations q p I := by
  rw [← (modulusReciprocity q p e hU z).symm.injective.eq_iff,
    modulusReciprocity_symm_artin, modulusReciprocity_symm_artin, modulusClass_eq_iff]

include e hU in
/-- A single sequence of common boundary powers tests equality. -/
theorem artin_eq_iff_boundaryPower (a b : ZeroCycle U.toScheme) :
    artin p z a = artin p z b ↔
      ∀ n : ℕ, a - b ∈ modulusRelations q p (boundaryPower U n) := by
  have := q.arithmetic_noetherian
  rw [artin_eq_iff_modulus q p e hU z]
  refine ⟨fun h n => h _, fun h I => ?_⟩
  obtain ⟨n, hn⟩ := boundaryPower_cofinal U I
  exact curveRelations_mono p (modulusConditions_mono q p hn) (h n)

include e hU in
theorem artin_ne_iff_exists_boundaryPower (a b : ZeroCycle U.toScheme) :
    artin p z a ≠ artin p z b ↔
      ∃ n : ℕ, a - b ∉ modulusRelations q p (boundaryPower U n) := by
  rw [ne_eq, artin_eq_iff_boundaryPower q p e hU z, not_forall]

include e hU in
theorem frobenius_eq_iff_boundaryPower (x y : closedPoints U.toScheme) :
    let := p.arithmetic_finite_residueField x
    let := p.arithmetic_finite_residueField y
    closedPointFrobenius z x = closedPointFrobenius z y ↔
      ∀ n : ℕ, ZeroCycle.point x - ZeroCycle.point y ∈
        modulusRelations q p (boundaryPower U n) := by
  let := p.arithmetic_finite_residueField x
  let := p.arithmetic_finite_residueField y
  rw [← artin_eq_iff_boundaryPower q p e hU z, artin_point, artin_point]
  exact Additive.ofMul.injective.eq_iff.symm

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
