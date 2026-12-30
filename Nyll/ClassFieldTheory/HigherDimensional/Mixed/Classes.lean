/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveClasses
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Presentation

/-! # The Wiesend topology on the class group of an arithmetic scheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian
attribute [local instance] sumSpace sumGroup

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local instance curveDecidable : DecidableEq (ClosedCurve p) := Classical.typeDecidableEq _
local instance cycleSpace (X : Scheme.{u}) : TopologicalSpace (ZeroCycle X) := ⊥
local instance cycleDiscrete (X : Scheme.{u}) : DiscreteTopology (ZeroCycle X) := ⟨rfl⟩

/-- One branch in the appropriate local class group. -/
def branch (C : ClosedCurve p) (x : closedPoints C.normalized) : C.model.Group :=
  C.model.cycles (ZeroCycle.point x)

/-- Its centre, counted with its residue-field multiplicity. -/
def centre (C : ClosedCurve p) (x : closedPoints C.normalized) : ZeroCycle X :=
  let := p.arithmetic_jacobson
  ZeroCycle.push C.inclusion (ZeroCycle.point x)

/-- All curve relations with the direct sum topology of §6, before
passing to any separated quotient. -/
def Classes := Presentation.Classes (branch p) (centre p)

instance : AddCommGroup (Classes p) := by unfold Classes; infer_instance
instance : TopologicalSpace (Classes p) := by unfold Classes; infer_instance
instance : IsTopologicalAddGroup (Classes p) := by unfold Classes; infer_instance

/-- Classes of zero cycles. -/
def cycles : ZeroCycle X →+ Classes p := Presentation.cycles (branch p) (centre p)

/-- Inclusion of a full curve summand. -/
def fromCurve (C : ClosedCurve p) : C.model.Group →+ Classes p :=
  Presentation.curve (branch p) (centre p) C

theorem continuous_fromCurve (C : ClosedCurve p) : Continuous (fromCurve p C) :=
  Presentation.continuous_curve (branch p) (centre p) C

theorem fromCurve_cycles (C : ClosedCurve p) (a : ZeroCycle C.normalized) :
    let := p.arithmetic_jacobson
    fromCurve p C (C.model.cycles a) = cycles p (ZeroCycle.push C.inclusion a) := by
  intro jac
  have he : (fromCurve p C).comp C.model.cycles = (cycles p).comp (ZeroCycle.push C.inclusion) :=
    ZeroCycle.hom_ext (Presentation.curve_point (branch p) (centre p) C)
  exact DFunLike.congr_fun he a

theorem isOpen_subgroup_iff (H : AddSubgroup (Classes p)) :
    IsOpen (H : Set (Classes p)) ↔ ∀ C, IsOpen (fromCurve p C ⁻¹' (H : Set (Classes p))) :=
  Presentation.isOpen_subgroup_iff (branch p) (centre p) H

local notation "D" => AddSubgroup.connectedComponentOfZero (Classes p)

instance : NonarchimedeanAddGroup (Classes p ⧸ D) :=
  (Presentation.component (branch p) (centre p)).1

/-- Kerz–Schmidt 7.2 including all the archimedean contributions. -/
theorem component_eq_curveClosure :
    D = (⨆ C : ClosedCurve p, (AddSubgroup.connectedComponentOfZero C.model.Group).map
      (fromCurve p C)).topologicalClosure :=
  (Presentation.component (branch p) (centre p)).2.1

theorem component_eq_iInf : D = ⨅ H : OpenAddSubgroup (Classes p), H.toAddSubgroup :=
  (Presentation.component (branch p) (centre p)).2.2

variable {B : Type*} [AddCommGroup B]

/-- Equality can be tested on cycles and each full curve group, even
for maps to a non-Hausdorff target. -/
theorem hom_ext {φ ψ : Classes p →+ B}
    (h : ∀ d, φ (cycles p d) = ψ (cycles p d))
    (hc : ∀ C x, φ (fromCurve p C x) = ψ (fromCurve p C x)) : φ = ψ :=
  Presentation.hom_ext (branch p) (centre p) h hc

/-- Compatible continuous maps on curves give a unique continuous map
on the class group. The compatibility uses just the point classes. -/
theorem existsUnique_lift [TopologicalSpace B] [IsTopologicalAddGroup B]
    (f : ZeroCycle X →+ B) (g : ∀ C : ClosedCurve p, C.model.Group →+ B)
    (hc : ∀ C, Continuous (g C))
    (he : ∀ C x, g C (branch p C x) = f (centre p C x)) :
    ∃! φ : Classes p →+ B, Continuous φ ∧
      (∀ d, φ (cycles p d) = f d) ∧ (∀ C x, φ (fromCurve p C x) = g C x) := by
  let φ := Presentation.lift (branch p) (centre p) f g he
  have hd : ∀ d, φ (cycles p d) = f d :=
    Presentation.lift_cycles (branch p) (centre p) f g he
  have hg : ∀ C x, φ (fromCurve p C x) = g C x :=
    Presentation.lift_curve (branch p) (centre p) f g he
  refine ⟨φ, ⟨Presentation.continuous_lift (branch p) (centre p) f g he hc, hd, hg⟩, ?_⟩
  rintro ψ ⟨-, hψ, hψ'⟩
  exact hom_ext p (fun d ↦ (hψ d).trans (hd d).symm)
    fun C x ↦ (hψ' C x).trans (hg C x).symm

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
