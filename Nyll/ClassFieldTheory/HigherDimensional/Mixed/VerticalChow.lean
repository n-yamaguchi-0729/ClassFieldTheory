/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.GeometricChow
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameClasses
public import Nyll.SchemeTheory.Cycles.Zero.ChangeBase

/-! # Forgetting boundary data on a vertical scheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (c : X ⟶ Spec (.of k)) [LocallyOfFiniteType c] [QuasiCompact c] [IsSeparated c]

/-- The map to integral zero-cycle classes in the finite field presentation. -/
def verticalToChow : Wiesend.Classes c →+ IntegerChowZero p :=
  (toChowZero p).comp (geometricEquiv p c).symm.toAddEquiv.toAddMonoidHom

@[simp]
theorem verticalToChow_cycles (d : ZeroCycle X) :
    verticalToChow p c (Wiesend.cycles c d) = IntegerChowZero.classOf p d := by
  change toChowZero p ((geometricEquiv p c).symm _) = _
  rw [geometricEquiv_symm_cycles, toChowZero_cycles]

theorem verticalToChow_surjective : Function.Surjective (verticalToChow p c) :=
  (toChowZero_surjective p).comp (geometricEquiv p c).symm.surjective

theorem verticalToChow_fromCurve (C : Wiesend.ClosedCurve c) (a : CurveClasses C.base)
    (ha : a ∈ curveBoundary C.base) :
    verticalToChow p c (Wiesend.fromCurve c C a) = 0 := by
  let _ : TopologicalSpace (IntegerChowZero p) := ⊥
  have : DiscreteTopology (IntegerChowZero p) := ⟨rfl⟩
  let g := (verticalToChow p c).comp (Wiesend.fromCurve c C)
  have hc : Continuous g := ((continuous_toChowZero p).comp
    (geometricEquiv p c).symm.continuous).comp (Wiesend.continuous_fromCurve c C)
  let V := curveBoundary C.base ⊓ g.ker
  have ho : IsOpen (V : Set (CurveClasses C.base)) :=
    (isOpen_curveBoundary C.base).inter ((isOpen_discrete ({0} : Set _)).preimage hc)
  let b := (QuotientAddGroup.mk' V).comp (curveCycles C.base)
  have := QuotientAddGroup.discreteTopology ho
  have hs : Function.Surjective b := denseRange_discrete.mp
    ((QuotientAddGroup.mk'_surjective V).denseRange.comp (curveCycles_dense C.base)
      QuotientAddGroup.continuous_mk)
  obtain ⟨d, hd⟩ := hs (QuotientAddGroup.mk a)
  have hu : curveCycles C.base d - a ∈ V := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    exact (map_sub (QuotientAddGroup.mk' V) _ _).trans (sub_eq_zero.mpr hd)
  have hm : curveCycles C.base d ∈ curveBoundary C.base :=
    by simpa only [sub_add_cancel] using (curveBoundary C.base).add_mem hu.1 ha
  obtain ⟨f, hf, rfl⟩ := (curveCycles_mem_boundary_iff C.base d).mp hm
  have he : g (curveCycles C.base (ZeroCycle.principal C.base f)) = g a :=
    sub_eq_zero.mp ((map_sub g _ _).symm.trans (AddMonoidHom.mem_ker.mp hu.2))
  change g a = 0
  have := p.arithmetic_jacobson
  rw [← he, AddMonoidHom.comp_apply, Wiesend.fromCurve_cycles, verticalToChow_cycles,
    ← IntegerChowZero.push_classOf (C.inclusion ≫ p) p C.inclusion rfl]
  exact (congrArg _ (ZeroCycle.integerClassOf_principal (C.inclusion ≫ p)
    (IsCurve.topologicalKrullDim_eq_one (f := C.base)) hf)).trans (map_zero _)

theorem wild_le_verticalToChow_ker : wildSubgroup c ≤ (verticalToChow p c).ker := by
  apply (wildSubgroup_le_iff c _).mpr
  intro C a ha
  exact verticalToChow_fromCurve p c C a
    (curveUnits_le_curveBoundary C.base (curveWild_le_curveUnits C.base ha))

/-- Even for an open singular variety the arithmetic Chow group is
an actual quotient of the tame class group. -/
def tameToChow : TameClasses c →+ IntegerChowZero p :=
  QuotientAddGroup.lift _ (verticalToChow p c) (wild_le_verticalToChow_ker p c)

theorem tameToChow_surjective : Function.Surjective (tameToChow p c) := by
  intro a
  obtain ⟨b, rfl⟩ := verticalToChow_surjective p c a
  exact ⟨tameQuotient c b, rfl⟩

@[simp]
theorem tameToChow_cycles (d : ZeroCycle X) :
    tameToChow p c (tameQuotient c (Wiesend.cycles c d)) = IntegerChowZero.classOf p d :=
  verticalToChow_cycles p c d

section Proper

variable (d : X ⟶ Spec (.of k)) [IsProper d]

theorem fieldEquiv_toChowZero (a : Classes p) :
    IntegerChowZero.fieldEquiv p d (toChowZero p a) = verticalChowEquiv p d a := by
  obtain ⟨b, rfl⟩ := cycles_surjective_of_proper_vertical p d a
  rw [toChowZero_cycles, IntegerChowZero.fieldEquiv_classOf, verticalChowEquiv_cycles]

include d in
theorem boundary_eq_bot_of_vertical_proper : boundary p = ⊥ := by
  rw [← toChowZero_ker, AddMonoidHom.ker_eq_bot_iff]
  intro a b h
  apply (verticalChowEquiv p d).injective
  rw [← fieldEquiv_toChowZero, ← fieldEquiv_toChowZero, h]

end Proper

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
