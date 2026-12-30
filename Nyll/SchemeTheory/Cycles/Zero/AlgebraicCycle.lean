/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.Degree
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

/-! # Zero-cycles and locally finite algebraic cycles -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ZeroCycle

variable {X Y : Scheme.{u}}

open Function.locallyFinsuppWithin

/-- View a zero-cycle as a Mathlib algebraic cycle by extension by zero. -/
def toCycle : ZeroCycle X →+ AlgebraicCycle X ℤ where
  toFun z :=
    let w := z.embDomain (Function.Embedding.subtype (· ∈ closedPoints X))
    { toFun := w
      supportWithinDomain' := Set.subset_univ _
      supportLocallyFiniteWithinDomain' := fun _ _ ↦
        ⟨Set.univ, Filter.univ_mem, (w.support.finite_toSet.subset fun _ hx ↦
          Finsupp.mem_support_iff.mpr hx.2)⟩ }
  map_zero' := by
    apply Function.locallyFinsuppWithin.ext
    intro x
    change Finsupp.embDomain (Function.Embedding.subtype (· ∈ closedPoints X))
      (0 : ZeroCycle X) x = (0 : ℤ)
    rw [Finsupp.embDomain_zero, zero_apply]
  map_add' z w := by
    apply Function.locallyFinsuppWithin.ext
    intro x
    change Finsupp.embDomain (Function.Embedding.subtype (· ∈ closedPoints X))
      (z + w) x = _
    rw [Finsupp.embDomain_add]
    rfl

@[simp]
theorem toCycle_closed (z : ZeroCycle X) (x : closedPoints X) : toCycle z x.val = z x :=
  Finsupp.embDomain_apply_self (Function.Embedding.subtype (· ∈ closedPoints X)) z x

/-- This extension introduces no components in positive dimension. -/
theorem toCycle_support (z : ZeroCycle X) : (toCycle z).support ⊆ closedPoints X := by
  intro x hx
  by_contra hn
  exact hx (Finsupp.embDomain_of_notMem_range (Function.Embedding.subtype (· ∈ closedPoints X)) z x
    (fun ⟨a, ha⟩ ↦ hn ((show a.val = x from ha) ▸ a.property)))

/-- The class of a point is the algebraic cycle with coefficient one at that point. -/
theorem toCycle_point [DecidableEq X] (x : closedPoints X) :
    toCycle (point x) = single x.val 1 := by
  apply Function.locallyFinsuppWithin.ext
  intro y
  rw [single_apply]
  by_cases h : y = x.val
  · subst y
    rw [ite_eq_left rfl, toCycle_closed, point, Finsupp.single_eq_same]
  rw [ite_eq_right h]
  by_cases hy : y ∈ closedPoints X
  · let a : closedPoints X := ⟨y, hy⟩
    change toCycle (point x) a.val = 0
    rw [toCycle_closed, point]
    exact Finsupp.single_eq_of_ne (fun he ↦ h (congrArg Subtype.val he))
  exact not_not.mp fun hn ↦ hy (toCycle_support _ hn)

variable [CompactSpace X]

/-- Retain the components at closed points. Quasi-compactness ensures finite support. -/
def ofCycle : AlgebraicCycle X ℤ →+ ZeroCycle X where
  toFun D := Finsupp.ofSupportFinite (fun x ↦ D x.val)
    (D.finite_support.preimage_embedding (Function.Embedding.subtype (· ∈ closedPoints X)))
  map_zero' := by ext; rfl
  map_add' D E := by ext; rfl

@[simp]
theorem ofCycle_apply (D : AlgebraicCycle X ℤ) (x : closedPoints X) :
    ofCycle D x = D x.val := rfl

@[simp]
theorem ofCycle_toCycle (z : ZeroCycle X) : ofCycle (toCycle z) = z :=
  Finsupp.ext (toCycle_closed z)

/-- Closed support is exactly the condition needed for recovery. -/
theorem toCycle_ofCycle (D : AlgebraicCycle X ℤ) (h : D.support ⊆ closedPoints X) :
    toCycle (ofCycle D) = D := by
  apply Function.locallyFinsuppWithin.ext
  intro x
  by_cases hx : x ∈ closedPoints X
  · exact toCycle_closed (ofCycle D) ⟨x, hx⟩
  exact (not_not.mp fun hn ↦ hx (toCycle_support (ofCycle D) hn)).trans
    (not_not.mp fun hn ↦ hx (h hn)).symm

/-- On zero-cycles the two degree homomorphisms coincide. -/
theorem degree_toCycle (f : X ⟶ Y) :
    (AlgebraicCycle.degree f).comp toCycle = degree f := by
  classical
  apply hom_ext
  intro x
  rw [AddMonoidHom.comp_apply, toCycle_point, AlgebraicCycle.degree_single, degree_point,
    nsmul_eq_mul, mul_one]

end AlgebraicGeometry.ZeroCycle
