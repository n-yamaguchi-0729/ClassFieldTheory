/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ArithmeticReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.FieldPoint

/-!
# Computing with arithmetic reciprocity on components

Given `h : ArithmeticSequence p z`, `h.componentEquiv` interchanges `cycleComponent`
and the Artin map, in particular a point and its arithmetic Frobenius. The equality
tests keep the original Wiesend class group as the source of the congruences.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "D" => AddSubgroup.connectedComponentOfZero (Classes p)

/-- The component of a zero cycle in the arithmetic Wiesend class group. -/
def cycleComponent : ZeroCycle X →+ (Classes p ⧸ D) :=
  (QuotientAddGroup.mk' D).comp (cycles p)

theorem cycleComponent_dense : DenseRange (cycleComponent p) :=
  (QuotientAddGroup.isQuotientMap_mk D).surjective.denseRange.comp
    (cycles_dense p) (QuotientAddGroup.isQuotientMap_mk D).continuous

/-- Congruence can be checked on cycles without choosing a geometric base point. -/
theorem cycleComponent_eq_iff (a b : ZeroCycle X) :
    cycleComponent p a = cycleComponent p b ↔ cycles p (a - b) ∈ D := by
  rw [← sub_eq_zero, ← map_sub]
  exact QuotientAddGroup.eq_zero_iff _

namespace ArithmeticSequence

variable {p} {Ω : Type u} [Field Ω] [IsSepClosed Ω] [IsIntegral X]
    {z : Spec (.of Ω) ⟶ X} (h : ArithmeticSequence p z)

include h

@[simp]
theorem componentEquiv_cycleComponent (a : ZeroCycle X) :
    h.componentEquiv (cycleComponent p a) = artin p z a :=
  reciprocity_cycles p z a

@[simp]
theorem componentEquiv_symm_artin (a : ZeroCycle X) :
    h.componentEquiv.symm (artin p z a) = cycleComponent p a :=
  h.componentEquiv.symm_apply_eq.mpr (h.componentEquiv_cycleComponent a).symm

theorem componentEquiv_point (x : closedPoints X) :
    let := p.arithmetic_finite_residueField x
    h.componentEquiv (cycleComponent p (ZeroCycle.point x)) =
      Additive.ofMul (closedPointFrobenius z x) :=
  reciprocity_point p z x

@[simp]
theorem componentEquiv_symm_frobenius (x : closedPoints X) :
    let := p.arithmetic_finite_residueField x
    h.componentEquiv.symm (Additive.ofMul (closedPointFrobenius z x)) =
      cycleComponent p (ZeroCycle.point x) :=
  h.componentEquiv.symm_apply_eq.mpr (h.componentEquiv_point x).symm

variable {E F : Type u} [Field E] [Finite E] [Field F] [Finite F]

@[simp]
theorem componentEquiv_symm_fieldPointFrobenius (x : Spec (.of E) ⟶ X) :
    h.componentEquiv.symm (Additive.ofMul (fieldPointFrobenius z x)) =
      QuotientAddGroup.mk (fieldClass p x) :=
  h.componentEquiv.symm_apply_eq.mpr (reciprocity_fieldClass p z x).symm

theorem reciprocity_eq_iff (a b : Classes p) :
    reciprocity p z a = reciprocity p z b ↔ a - b ∈ D := by
  rw [← h.kernel, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]

theorem artin_eq_iff (a b : ZeroCycle X) :
    artin p z a = artin p z b ↔ cycles p (a - b) ∈ D := by
  rw [← h.componentEquiv_cycleComponent, ← h.componentEquiv_cycleComponent,
    h.componentEquiv.injective.eq_iff, cycleComponent_eq_iff]

theorem artin_eq_zero_iff (a : ZeroCycle X) :
    artin p z a = 0 ↔ cycles p a ∈ D := by
  rw [← h.kernel, AddMonoidHom.mem_ker, reciprocity_cycles]

theorem frobenius_eq_iff (x y : closedPoints X) :
    (let := p.arithmetic_finite_residueField x
     let := p.arithmetic_finite_residueField y
     closedPointFrobenius z x = closedPointFrobenius z y) ↔
      cycles p (ZeroCycle.point x - ZeroCycle.point y) ∈ D := by
  have := p.arithmetic_finite_residueField x
  have := p.arithmetic_finite_residueField y
  rw [← h.artin_eq_iff, artin_point, artin_point, Additive.ofMul.injective.eq_iff]

theorem frobenius_eq_one_iff (x : closedPoints X) :
    (let := p.arithmetic_finite_residueField x
     closedPointFrobenius z x = 1) ↔ cycles p (ZeroCycle.point x) ∈ D := by
  have := p.arithmetic_finite_residueField x
  rw [← h.artin_eq_zero_iff, artin_point]
  exact Additive.ofMul.injective.eq_iff.symm

/-- Points over different finite fields are compared with their multiplicities. -/
theorem fieldPointFrobenius_eq_iff (x : Spec (.of E) ⟶ X) (y : Spec (.of F) ⟶ X) :
    fieldPointFrobenius z x = fieldPointFrobenius z y ↔
      fieldClass p x - fieldClass p y ∈ D := by
  rw [← h.reciprocity_eq_iff, reciprocity_fieldClass, reciprocity_fieldClass,
    Additive.ofMul.injective.eq_iff]

end ArithmeticSequence

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
