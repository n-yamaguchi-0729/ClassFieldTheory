/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Classes
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Henselian
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.DensePresentation

/-! # The henselian presentation of Wiesend's class group

We use the relative separable closure of the global field in each
nonarchimedean completion and the relative algebraic closure at
archimedean places. Only missing places carry a local unit coordinate.
The topology is the quotient of the direct sum with these summands. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

namespace CurveModel

variable {T : Scheme.{u}} [IsIntegral T] (m : CurveModel T)

/-- The subgroup with henselian boundary coordinates on this curve. -/
def henselian : AddSubgroup m.Group := by
  cases m with
  | vertical v c => exact henselianCurveClasses c
  | horizontal K j =>
    exact (Arithmetic.henselianClasses K (Arithmetic.places K (Set.range j))).toAddSubgroup

theorem cycles_mem_henselian (d : ZeroCycle T) : m.cycles d ∈ m.henselian := by
  cases m with
  | vertical v c => exact curveCycles_mem_henselianCurveClasses c d
  | horizontal K j => exact Arithmetic.cycles_mem_henselianClasses K j d

theorem dense_henselian : Dense (m.henselian : Set m.Group) := by
  intro x
  refine closure_mono ?_ (m.cycles_dense x)
  rintro _ ⟨d, rfl⟩
  exact m.cycles_mem_henselian d

end CurveModel

open ProCGroups.Abelian
attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- The family of henselian summands indexed by closed curves. -/
abbrev henselianSummands (C : ClosedCurve p) := C.model.henselian

omit [LocallyOfFiniteType p] in
theorem branch_mem_henselian (C : ClosedCurve p) (x : closedPoints C.normalized) :
    branch p C x ∈ henselianSummands p C :=
  C.model.cycles_mem_henselian (ZeroCycle.point x)

/-- The local branch class, before imposing its relation with the centre. -/
abbrev henselianBranch := Presentation.restrictedBranch (branch p)
  (henselianSummands p) (branch_mem_henselian p)

/-- The group $C^h(X)$ of Kerz, §10. All cycle relations are imposed
algebraically, before taking any separated quotient. -/
def HenselianClasses := Presentation.Classes (henselianBranch p) (centre p)

instance : AddCommGroup (HenselianClasses p) := by unfold HenselianClasses; infer_instance
instance : TopologicalSpace (HenselianClasses p) := by unfold HenselianClasses; infer_instance
instance : IsTopologicalAddGroup (HenselianClasses p) := by unfold HenselianClasses; infer_instance

/-- Image of a zero-cycle in the henselian presentation. -/
def henselianCycles : ZeroCycle X →+ HenselianClasses p :=
  Presentation.cycles (henselianBranch p) (centre p)

/-- Map from a single henselian curve group. -/
def henselianCurve (C : ClosedCurve p) : C.model.henselian →+ HenselianClasses p :=
  Presentation.curve (henselianBranch p) (centre p) C

theorem continuous_henselianCurve (C : ClosedCurve p) : Continuous (henselianCurve p C) :=
  Presentation.continuous_curve (henselianBranch p) (centre p) C

/-- The natural comparison from henselizations to completions. -/
def henselianInclusion : HenselianClasses p →+ Classes p :=
  Presentation.inclusion (branch p) (centre p) (henselianSummands p) (branch_mem_henselian p)

@[simp]
theorem henselianInclusion_cycles (d : ZeroCycle X) :
    henselianInclusion p (henselianCycles p d) = cycles p d :=
  Presentation.inclusion_cycles (branch p) (centre p) (henselianSummands p)
    (branch_mem_henselian p) d

@[simp]
theorem henselianInclusion_curve (C : ClosedCurve p) (x : C.model.henselian) :
    henselianInclusion p (henselianCurve p C x) = fromCurve p C x :=
  Presentation.inclusion_curve (branch p) (centre p) (henselianSummands p)
    (branch_mem_henselian p) C x

theorem injective_henselianInclusion : Function.Injective (henselianInclusion p) :=
  Presentation.inclusion_injective (branch p) (centre p) (henselianSummands p)
    (branch_mem_henselian p)

theorem continuous_henselianInclusion : Continuous (henselianInclusion p) :=
  Presentation.continuous_inclusion (branch p) (centre p) (henselianSummands p)
    (branch_mem_henselian p)

theorem dense_henselianInclusion : DenseRange (henselianInclusion p) :=
  Presentation.dense_inclusion (branch p) (centre p) (henselianSummands p)
    (branch_mem_henselian p) fun C => C.model.dense_henselian

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
