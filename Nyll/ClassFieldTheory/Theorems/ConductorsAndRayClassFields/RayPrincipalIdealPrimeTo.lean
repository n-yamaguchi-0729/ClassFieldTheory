module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Basic
public import Nyll.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayPrincipalIdealSubgroup
public import Nyll.ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayPrincipalIdealMembership
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Ideal
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.Core
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.IdealMap
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalCore

/-!
# Ray-principal ideals are prime to the modulus

The local congruence condition makes the corresponding principal idèle
integral-unit-valued at every finite prime in the modulus support.
-/

public section

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain

universe u

/-- A ray-principal fractional ideal has zero exponent at every finite
prime in the modulus support. -/
theorem rayPrincipalIdealSubgroup_le_primeToIdeals
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) :
    rayPrincipalIdealSubgroup m ≤ rayClassPrimeToIdeals m := by
  intro I hI
  obtain ⟨x, hx, hIx⟩ := (mem_rayPrincipalIdealSubgroup_iff m I).1 hI
  intro v hv
  rw [← hIx, ← IdeleGroup.fractionalIdeal_principalIdele]
  change FractionalIdeal.count K v
      (((NumberFieldFractionalIdealGroup.factorization (K := K))
        (FiniteAdeleRing.valuationVector
          (NumberField.IdeleGroup.finitePart (IdeleGroup.principalIdele K x))) :
            NumberFieldFractionalIdealGroup K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0
  rw [NumberFieldFractionalIdealGroup.count_factorization,
    FiniteAdeleRing.valuationVector_apply]
  apply (FiniteIdeleGroup.localOrder_eq_zero_iff v
    (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K x))).2
  apply ClassFieldTheory.rayLocalHigherUnitGroup_le_integralUnits v (m.finitePart v)
  exact hx.1 v hv

end ClassFieldTheory
