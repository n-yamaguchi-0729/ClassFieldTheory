/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.AlgebraicCycle
public import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension
public import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardChow.Functoriality

/-! # Closed-point coordinates on the zeroth cycle group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.ZeroCycle

variable {X Y : Scheme.{u}} (C : ChowSituation.{u}) [JacobsonSpace C.S]
    (hδ : ∀ s : C.S, IsClosed ({s} : Set C.S) → C.dimensionFunction s = 0)
    (p : X ⟶ C.S) [LocallyOfFiniteType p]

include hδ in
/-- Over a Jacobson base whose dimension function vanishes at closed points,
the zero-dimensional points of a locally finite type scheme are exactly its
closed points. This applies to the field situation and also to arithmetic bases. -/
theorem dimension_zero_iff_closed (x : X) :
    relativeDimension C.dimensionFunction p x = 0 ↔ x ∈ closedPoints X := by
  refine ⟨fun hx ↦ ?_, relativeDimension_eq_zero_of_isClosed C hδ p x⟩
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨z, hz, hc⟩ := nonempty_inter_closedPoints (Z := closure ({x} : Set X))
    ⟨x, subset_closure (Set.mem_singleton x)⟩ isClosed_closure.isLocallyClosed
  by_cases h : x = z
  · exact h.symm ▸ hc
  obtain ⟨d, hd⟩ := relativeDimension_isDimensionFunction
    C.isUniversallyCatenary C.dimensionFunction p
  have hlt := d.strictAnti_specializes (specializes_iff_mem_closure.mpr hz) h
  rw [hd x, hd z, relativeDimension_eq_zero_of_isClosed C hδ p z hc, hx] at hlt
  exact (lt_irrefl _ hlt).elim

include hδ in
/-- A zero-cycle in the sense of Stacks is an algebraic cycle supported
on the closed points. -/
theorem mem_zeroCycles_iff (D : AlgebraicCycle X ℤ) :
    D ∈ cyclesOfDimension C p 0 ↔ D.support ⊆ closedPoints X := by
  rw [mem_cyclesOfDimension_iff_forall_point]
  exact ⟨fun h x hx ↦ (dimension_zero_iff_closed C hδ p x).mp (h x hx),
    fun h x hx ↦ (dimension_zero_iff_closed C hδ p x).mpr (h hx)⟩

variable [CompactSpace X]

/-- Closed-point coordinates on the cycle group used to define Chow homology. -/
def equiv : ZeroCycle X ≃+ CycleGroup C p 0 where
  toFun z := ⟨toCycle z, (mem_zeroCycles_iff C hδ p _).mpr (toCycle_support z)⟩
  invFun D := ofCycle D.val
  left_inv z := ofCycle_toCycle z
  right_inv D := Subtype.ext (toCycle_ofCycle _ ((mem_zeroCycles_iff C hδ p _).mp D.property))
  map_add' z w := Subtype.ext (map_add toCycle z w)

/-- The cycle underlying the Stacks representative is extension by zero. -/
@[simp]
theorem equiv_val (z : ZeroCycle X) : (equiv C hδ p z).val = toCycle z := rfl

/-- Recover the coefficient at a closed point by evaluation. -/
@[simp]
theorem equiv_symm_apply (D : CycleGroup C p 0) (x : closedPoints X) :
    (equiv C hδ p).symm D x = D.val x.val := rfl

end AlgebraicGeometry.ZeroCycle
