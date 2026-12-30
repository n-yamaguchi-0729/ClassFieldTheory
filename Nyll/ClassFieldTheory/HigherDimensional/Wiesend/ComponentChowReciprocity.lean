/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ComponentChow

/-! # Commutativity of both reciprocity isomorphisms with the Chow comparison -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}}

variable (p : X ⟶ Spec (.of k)) (z : Spec (.of Ω) ⟶ X)

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "Γ" => abelianArithmetic k (AlgebraicClosure k) p z

theorem mem_geometricKernel_iff (g : Additive G) :
    g ∈ GeometricKernel p z ↔ Γ g.toMul = 1 := by
  have e := profiniteDegree_eq_intCast p z g.toMul 0
  rw [Int.cast_zero, show Multiplicative.ofAdd (0 : ℤ) = 1 from rfl, map_one] at e
  exact e

/-- The profinite-degree kernel and the arithmetic Galois kernel are the same subgroup,
written in the two notations used for Wiesend and Chow reciprocity. -/
def arithmeticKernelEquiv : Multiplicative (GeometricKernel p z) ≃ₜ* (Γ).toMonoidHom.ker where
  toFun a := ⟨a.toAdd.val.toMul, (mem_geometricKernel_iff p z _).mp a.toAdd.property⟩
  invFun b := Multiplicative.ofAdd ⟨Additive.ofMul b.val,
    (mem_geometricKernel_iff p z _).mpr b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_toMul.comp (continuous_subtypeVal.comp continuous_toAdd)).subtype_mk _
  continuous_invFun :=
    continuous_ofAdd.comp ((continuous_ofMul.comp continuous_subtypeVal).subtype_mk _)

@[simp]
theorem arithmeticKernelEquiv_val (g : GeometricKernel p z) :
    (arithmeticKernelEquiv p z (Multiplicative.ofAdd g)).val = g.val.toMul := rfl

@[simp]
theorem arithmeticKernelEquiv_symm_val (g : (Γ).toMonoidHom.ker) :
    ((arithmeticKernelEquiv p z).symm g).toAdd.val = Additive.ofMul g.val := rfl

variable [IsIntegral X] [IsProper p] [Smooth p]

local notation "C" => proper_isClassFieldTheory p z
local notation "W" => properComponentSequence p z

/-- Passing to Chow classes before taking the arithmetic pair leaves both coordinates
unchanged. -/
theorem chow_arithmeticEquiv (x : SeparatedClasses p) :
    (C).equiv (Multiplicative.ofAdd (properSeparatedEquiv p x)) =
      ((W).arithmeticEquiv x).toMul := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change (C).equiv (Multiplicative.ofAdd (properSeparatedEquiv p (QuotientAddGroup.mk a))) =
    ((W).arithmeticEquiv (QuotientAddGroup.mk a)).toMul
  apply Subtype.ext
  rw [(C).equiv_val, properSeparatedEquiv_mk, properEquiv_reciprocity, properEquiv_degree,
    (W).arithmeticEquiv_mk]

/-- Recover the Chow class from the arithmetic pair via the separated Wiesend class. -/
theorem chow_arithmeticEquiv_symm (g : arithmeticFiber p z) :
    ((C).equiv.symm g).toAdd =
      properSeparatedEquiv p ((W).arithmeticEquiv.symm (Additive.ofMul g)) := by
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_toAdd, MulEquiv.symm_apply_eq, chow_arithmeticEquiv,
    ContinuousAddEquiv.apply_symm_apply, toMul_ofMul]

/-- The diagram for the geometric parts commutes on every separated degree-zero class. -/
theorem chow_degreeZeroEquiv (x : DegreeZeroClasses p) :
    (C).degreeZeroEquiv (Multiplicative.ofAdd (properSeparatedDegreeZeroEquiv p x)) =
      arithmeticKernelEquiv p z (Multiplicative.ofAdd ((W).degreeZeroEquiv x)) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change (C).degreeZeroEquiv (Multiplicative.ofAdd
    (properSeparatedDegreeZeroEquiv p (QuotientAddGroup.mk a))) =
      arithmeticKernelEquiv p z (Multiplicative.ofAdd
        ((W).degreeZeroEquiv (QuotientAddGroup.mk a)))
  apply Subtype.ext
  rw [(C).degreeZeroEquiv_val, arithmeticKernelEquiv_val, properSeparatedDegreeZeroEquiv_mk,
    properDegreeZeroEquiv_val, properEquiv_reciprocity, (W).degreeZeroEquiv_mk,
    reciprocityZero_val]

/-- Inverting the two degree-zero isomorphisms gives the same Chow class. -/
theorem chow_degreeZeroEquiv_symm (g : (Γ).toMonoidHom.ker) :
    ((C).degreeZeroEquiv.symm g).toAdd =
      properSeparatedDegreeZeroEquiv p
        ((W).degreeZeroEquiv.symm ((arithmeticKernelEquiv p z).symm g).toAdd) := by
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_toAdd, MulEquiv.symm_apply_eq, chow_degreeZeroEquiv,
    ContinuousAddEquiv.apply_symm_apply, ofAdd_toAdd,
    ContinuousMulEquiv.apply_symm_apply]

end HigherDimensionalClassFieldTheory.Wiesend
