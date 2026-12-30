/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.ClosedPoint

/-! # The unramified Artin map on zero-cycles -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (z : Spec (.of Ω) ⟶ X)

/-- Unramified reciprocity on zero-cycles before taking the Chow quotient.
The target is written additively to match the group of cycles. -/
def artin : ZeroCycle X →+ Additive (TopologicalAbelianization π₁ᵉᵗ(z)) :=
  ZeroCycle.lift fun x ↦
    let := p.finite_residueField_of_closed x
    Additive.ofMul (closedPointFrobenius z x)

/-- A closed point is sent to arithmetic Frobenius, with multiplicity one. -/
@[simp]
theorem artin_point (x : closedPoints X) :
    let := p.finite_residueField_of_closed x
    artin p z (ZeroCycle.point x) = Additive.ofMul (closedPointFrobenius z x) :=
  ZeroCycle.lift_point _ _

/-- Change of geometric base point commutes with reciprocity on cycles. -/
theorem artin_basePoint {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] (z' : Spec (.of Ω') ⟶ X)
    (a : ZeroCycle X) :
    abelianBasePoint z z' (artin p z a).toMul = (artin p z' a).toMul := by
  let φ := MonoidHom.toAdditive (abelianBasePoint z z').toMonoidHom
  have he : φ.comp (artin p z) = artin p z' := by
    apply ZeroCycle.hom_ext
    intro x
    have := p.finite_residueField_of_closed x
    rw [AddMonoidHom.comp_apply, artin_point, artin_point]
    exact congrArg Additive.ofMul (abelianBasePoint_fieldPointFrobenius z
      (E := X.residueField x.val) (X.fromSpecResidueField x.val) z')
  exact congrArg Additive.toMul (DFunLike.congr_fun he a)

/-- The cycle Artin map commutes with pushforward. Both schemes may be
locally of finite type over different finite fields. -/
theorem artin_push {l Ω' : Type u} [Field l] [Finite l] [Field Ω'] [IsSepClosed Ω']
    {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Spec (.of l)) [LocallyOfFiniteType q]
    (y : Spec (.of Ω') ⟶ Y) (f : X ⟶ Y) [LocallyOfFiniteType f] (a : ZeroCycle X) :
    let := LocallyOfFiniteType.jacobsonSpace q
    abelianFundamentalGroupHom z f y (artin p z a).toMul =
      (artin q y (ZeroCycle.push f a)).toMul := by
  intro jac
  let φ := MonoidHom.toAdditive (abelianFundamentalGroupHom z f y).toMonoidHom
  have he : φ.comp (artin p z) = (artin q y).comp (ZeroCycle.push f) := by
    apply ZeroCycle.hom_ext
    intro x
    have := p.finite_residueField_of_closed x
    have := q.finite_residueField_of_closed (f.onClosedPoints x)
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, artin_point, ZeroCycle.push_point,
      map_nsmul, artin_point, ← ofMul_pow]
    exact congrArg Additive.ofMul (closedPointFrobenius_map z f y x)
  exact congrArg Additive.toMul (DFunLike.congr_fun he a)

end HigherDimensionalClassFieldTheory
