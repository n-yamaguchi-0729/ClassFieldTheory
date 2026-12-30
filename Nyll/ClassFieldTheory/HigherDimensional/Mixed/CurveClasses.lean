/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveModel
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveMap
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.OpenCurve
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.LocallyCompact

/-! # Full curve summands for arithmetic schemes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

namespace CurveModel

variable {T : Scheme.{u}} (m : CurveModel T)

/-- The full open curve class group in the appropriate characteristic. -/
def Group : Type u := by
  cases m with
  | vertical v c => exact CurveClasses c
  | horizontal K j =>
    exact Additive (Arithmetic.Classes K (Arithmetic.places K (Set.range j)))

instance : AddCommGroup m.Group := by
  cases m with
  | vertical v c => exact inferInstanceAs (AddCommGroup (CurveClasses c))
  | horizontal K j =>
    exact inferInstanceAs
      (AddCommGroup (Additive (Arithmetic.Classes K (Arithmetic.places K (Set.range j)))))

instance : TopologicalSpace m.Group := by
  cases m with
  | vertical v c => exact inferInstanceAs (TopologicalSpace (CurveClasses c))
  | horizontal K j =>
    exact inferInstanceAs
      (TopologicalSpace (Additive (Arithmetic.Classes K (Arithmetic.places K (Set.range j)))))

instance : IsTopologicalAddGroup m.Group := by
  cases m with
  | vertical v c => exact inferInstanceAs (IsTopologicalAddGroup (CurveClasses c))
  | horizontal K j =>
    exact inferInstanceAs
      (IsTopologicalAddGroup (Additive (Arithmetic.Classes K (Arithmetic.places K (Set.range j)))))

instance : LocallyCompactSpace m.Group := by
  cases m with
  | vertical v c => exact locallyCompact_curveClasses c
  | horizontal K j =>
    exact inferInstanceAs
      (LocallyCompactSpace (Arithmetic.Classes K (Arithmetic.places K (Set.range j))))

variable [IsIntegral T]

/-- Divisor map in the chosen summand. -/
def cycles : ZeroCycle T →+ m.Group := by
  cases m with
  | vertical v c => exact curveCycles c
  | horizontal K j => exact Arithmetic.cycles K j

theorem cycles_dense : DenseRange m.cycles := by
  cases m with
  | vertical v c => exact curveCycles_dense c
  | horizontal K j => exact Arithmetic.cycles_dense K j

variable {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ T)

open AlgebraicGeometry.FiniteEtale

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)

/-- Reciprocity with the arithmetic normalization on both sorts of curves. -/
def reciprocity : m.Group →+ Additive Π := by
  cases m with
  | vertical v c => exact curveArtin c z
  | horizontal K j =>
    exact (Arithmetic.curveReciprocity K j z).toMonoidHom.toAdditive

theorem continuous_reciprocity : Continuous (m.reciprocity z) := by
  cases m with
  | vertical v c => exact continuous_curveArtin c z
  | horizontal K j => exact (Arithmetic.curveReciprocity K j z).continuous

theorem reciprocity_point (x : closedPoints T) [Finite (T.residueField x.val)] :
    m.reciprocity z (m.cycles (ZeroCycle.point x)) = Additive.ofMul (closedPointFrobenius z x) := by
  cases m with
  | vertical v c =>
    change curveArtin c z (curveCycles c (ZeroCycle.point x)) = _
    rw [curveCycles_point]
    exact (exists_curveArtin c z).choose_spec.2.2.2 x
  | horizontal K j => exact congrArg Additive.ofMul (Arithmetic.curveReciprocity_point K j z x)

end CurveModel

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
