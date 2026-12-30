/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClosedCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveClasses
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Presentation
public import Nyll.SchemeTheory.Cycles.Zero.Degree

/-! # The geometric Wiesend group

We use the presentation with one full idèle class group of the open
normalization per closed curve. The image of an interior place is glued
to the cycle of its centre with its residue multiplicity. This retains
the entire completed multiplicative group at every omitted place.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] sumSpace sumGroup

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]

local instance curveDecidable : DecidableEq (ClosedCurve p) := Classical.typeDecidableEq _
local instance cycleSpace (X : Scheme.{u}) : TopologicalSpace (ZeroCycle X) := ⊥
local instance cycleDiscrete (X : Scheme.{u}) : DiscreteTopology (ZeroCycle X) := ⟨rfl⟩

/-- The maps of the individual branches of all the curves into their class groups. -/
def branch (C : ClosedCurve p) := curvePoint C.base

/-- Push each branch to its actual centre with the residue multiplicity. -/
def centre (C : ClosedCurve p) (x : closedPoints C.normalized) : ZeroCycle X :=
  let := LocallyOfFiniteType.jacobsonSpace p
  ZeroCycle.push C.inclusion (ZeroCycle.point x)

/-- The geometric class group with unrestricted ramification at infinity.
We give it the quotient topology, including when the relation subgroup
fails to be closed. -/
def Classes := Presentation.Classes (branch p) (centre p)

instance : AddCommGroup (Classes p) := by unfold Classes; infer_instance
instance : TopologicalSpace (Classes p) := by unfold Classes; infer_instance
instance : IsTopologicalAddGroup (Classes p) := by unfold Classes; infer_instance

/-- Cycle classes prior to any separation. -/
def cycles : ZeroCycle X →+ Classes p := Presentation.cycles (branch p) (centre p)

/-- The map from a normalized curve into the class group. -/
def fromCurve (C : ClosedCurve p) : CurveClasses C.base →+ Classes p :=
  Presentation.curve (branch p) (centre p) C

theorem continuous_fromCurve (C : ClosedCurve p) : Continuous (fromCurve p C) :=
  Presentation.continuous_curve (branch p) (centre p) C

theorem fromCurve_point (C : ClosedCurve p) (x : closedPoints C.normalized) :
    let := LocallyOfFiniteType.jacobsonSpace p
    fromCurve p C (curvePoint C.base x) =
      C.inclusion.residueDegree x.val •
        cycles p (ZeroCycle.point (C.inclusion.onClosedPoints x)) := by
  intro jac
  have h : fromCurve p C (curvePoint C.base x) =
      cycles p (ZeroCycle.push C.inclusion (ZeroCycle.point x)) :=
    Presentation.curve_point (branch p) (centre p) C x
  rw [h, ZeroCycle.push_point, map_nsmul]

theorem isOpen_subgroup_iff (H : AddSubgroup (Classes p)) :
    IsOpen (H : Set (Classes p)) ↔ ∀ C, IsOpen (fromCurve p C ⁻¹' (H : Set (Classes p))) :=
  Presentation.isOpen_subgroup_iff (branch p) (centre p) H

/-- Kerz–Schmidt 7.2 over a finite field. In this case all local factors
are totally disconnected. -/
instance [QuasiCompact p] : NonarchimedeanAddGroup (Classes p) := by
  have (C : ClosedCurve p) : LocallyCompactSpace (CurveClasses C.base) :=
    locallyCompact_curveClasses C.base
  have (C : ClosedCurve p) : TotallyDisconnectedSpace (CurveClasses C.base) :=
    totallyDisconnected_curveClasses C.base
  exact Presentation.nonarchimedean (branch p) (centre p)

theorem component_eq_iInf [QuasiCompact p] :
    AddSubgroup.connectedComponentOfZero (Classes p) =
      ⨅ H : OpenAddSubgroup (Classes p), H.toAddSubgroup := by
  have (C : ClosedCurve p) : LocallyCompactSpace (CurveClasses C.base) :=
    locallyCompact_curveClasses C.base
  exact (Presentation.component (branch p) (centre p)).2.2

theorem degree_compatible (C : ClosedCurve p) (x : closedPoints C.normalized) :
    curveDegree C.base (branch p C x) = ZeroCycle.degree p (centre p C x) := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have h := DFunLike.congr_fun (ZeroCycle.degree_push C.inclusion p) (ZeroCycle.point x)
  rw [C.inclusion_base, ZeroCycle.degree_point] at h
  exact (curveDegree_point C.base x).trans h.symm

/-- Arithmetic degree on the class group, over the original base field. -/
def degree : Classes p →+ ℤ :=
  Presentation.lift (branch p) (centre p) (ZeroCycle.degree p) (fun C ↦ curveDegree C.base)
    (degree_compatible p)

theorem continuous_degree : Continuous (degree p) :=
  Presentation.continuous_lift (branch p) (centre p) (ZeroCycle.degree p)
    (fun C ↦ curveDegree C.base) (degree_compatible p) (fun C ↦ continuous_curveDegree C.base)

@[simp]
theorem degree_cycles (d : ZeroCycle X) : degree p (cycles p d) = ZeroCycle.degree p d :=
  Presentation.lift_cycles (branch p) (centre p) _ _ (degree_compatible p) d

@[simp]
theorem degree_fromCurve (C : ClosedCurve p) (a : CurveClasses C.base) :
    degree p (fromCurve p C a) = curveDegree C.base a :=
  Presentation.lift_curve (branch p) (centre p) _ _ (degree_compatible p) C a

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
    (f : ZeroCycle X →+ B) (g : ∀ C : ClosedCurve p, CurveClasses C.base →+ B)
    (hc : ∀ C, Continuous (g C))
    (he : ∀ C x, g C (curvePoint C.base x) = f (centre p C x)) :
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

end HigherDimensionalClassFieldTheory.Wiesend
