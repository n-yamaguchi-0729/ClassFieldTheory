/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.Class
public import Mathlib.Topology.Compactness.LocallyFinite

/-! # Descent from closed points to the zeroth Chow group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.ZeroCycle

variable {X Y : Scheme.{u}} (C : ChowSituation.{u}) [JacobsonSpace C.S]
    (hδ : ∀ s : C.S, IsClosed ({s} : Set C.S) → C.dimensionFunction s = 0)
    (p : X ⟶ C.S) [LocallyOfFiniteType p]
    [CompactSpace X] {A : Type*} [AddCommGroup A] (f : ZeroCycle X →+ A)
    (h : ∀ (V : X.IdealSheafData) (hV : IsIntegral V.subscheme),
      schemeDeltaDimension C (V.subschemeι ≫ p) = ((1 : ℤ) : EInt) →
      ∀ g : (rationalFunctions V.subscheme)ˣ,
        f (ofCycle (principalDivisorPushforward C p V hV g)) = 0)

omit [JacobsonSpace C.S] in
include h in
/-- For quasi-compact schemes it suffices to check rational equivalence on one
integral closed curve and a single nonzero rational function at a time. -/
theorem rationalEquivalences_le_ker :
    rationalEquivalences C p 0 ≤ ((f.comp ofCycle).comp (cyclesOfDimension C p 0).subtype).ker := by
  intro α hα
  obtain ⟨J, W, hW, hd, hl, g, he⟩ := hα
  let := hl.fintypeOfCompact fun j ↦ by
    have := hW j
    rw [← (W j).range_subschemeι]
    exact Set.range_nonempty _
  have heq : α.val = ∑ j, principalDivisorPushforward C p (W j) (hW j) (g j) := by
    apply Function.locallyFinsuppWithin.ext
    intro x
    rw [he x, principalDivisorFamilyCoefficient, finsum_eq_sum_of_fintype,
      Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
  change f (ofCycle α.val) = 0
  rw [heq, map_sum, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ h (W j) (hW j) (by simpa only [zero_add] using hd j) (g j)

/-- Descend a homomorphism on zero-cycles which vanishes on these generators. -/
def descend : chowGroup C p 0 →+ A :=
  QuotientAddGroup.lift (rationalEquivalences C p 0)
    ((f.comp ofCycle).comp (cyclesOfDimension C p 0).subtype)
    (rationalEquivalences_le_ker C p f h)

/-- Evaluation of the descended homomorphism on any representative. -/
@[simp]
theorem descend_toChow (z : ZeroCycle X) :
    descend C p f h (toChow C hδ p z) = f z := by
  change f (ofCycle (toCycle z)) = f z
  rw [ofCycle_toCycle]

end AlgebraicGeometry.ZeroCycle
