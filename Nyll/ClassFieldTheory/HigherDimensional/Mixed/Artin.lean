/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ArithmeticClosedPoint
public import Nyll.ClassFieldTheory.HigherDimensional.ZeroCycles.Artin

/-! # Arithmetic Frobenius on cycles, independent of the characteristic -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] (z : Spec (.of Ω) ⟶ X)

/-- Closed-point Artin on every integral arithmetic scheme. -/
def artin : ZeroCycle X →+ Additive (TopologicalAbelianization π₁ᵉᵗ(z)) :=
  ZeroCycle.lift fun x ↦
    let := p.arithmetic_finite_residueField x
    Additive.ofMul (closedPointFrobenius z x)

@[simp]
theorem artin_point (x : closedPoints X) :
    let := p.arithmetic_finite_residueField x
    artin p z (ZeroCycle.point x) = Additive.ofMul (closedPointFrobenius z x) :=
  ZeroCycle.lift_point _ _

/-- Comparison with the geometric Artin map for any field of constants. -/
theorem artin_geometric {k : Type u} [Field k] [Finite k] (c : X ⟶ Spec (.of k))
    [LocallyOfFiniteType c] :
    artin p z = HigherDimensionalClassFieldTheory.artin c z := by
  apply ZeroCycle.hom_ext
  intro x
  rw [artin_point, HigherDimensionalClassFieldTheory.artin_point]

theorem artin_push (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q]
    (y : Spec (.of Ω') ⟶ Y) (f : X ⟶ Y) [LocallyOfFiniteType f] (a : ZeroCycle X) :
    let := q.arithmetic_jacobson
    abelianFundamentalGroupHom z f y (artin p z a).toMul =
      (artin q y (ZeroCycle.push f a)).toMul := by
  intro jac
  let φ := MonoidHom.toAdditive (abelianFundamentalGroupHom z f y).toMonoidHom
  have he : φ.comp (artin p z) = (artin q y).comp (ZeroCycle.push f) := by
    apply ZeroCycle.hom_ext
    intro x
    have := p.arithmetic_finite_residueField x
    have := q.arithmetic_finite_residueField (f.onClosedPoints x)
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, artin_point, ZeroCycle.push_point,
      map_nsmul, artin_point, ← ofMul_pow]
    exact congrArg Additive.ofMul (closedPointFrobenius_map z f y x)
  exact congrArg Additive.toMul (DFunLike.congr_fun he a)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
