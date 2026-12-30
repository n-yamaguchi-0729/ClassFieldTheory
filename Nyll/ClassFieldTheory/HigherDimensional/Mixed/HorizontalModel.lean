/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ArithmeticSequence
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormComparison

/-! # The arithmetic sequence for every normal horizontal curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale Topology

variable (K : Type u) [Field K] [NumberField K]
    {X : Scheme.{u}} [IsIntegral X] (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "U" => Arithmetic.places K (Set.range j)
local notation "C" => Arithmetic.Classes K U

/-- Change from normalized-curve coordinates to the usual number-field
idèle class group modulo interior units. -/
def horizontalEquiv : Classes p ≃ₜ+ Additive C := curveEquiv p (.horizontal K j)

@[simp]
theorem horizontalEquiv_cycles (a : ZeroCycle X) :
    horizontalEquiv K j p (cycles p a) = Arithmetic.cycles K j a :=
  curveEquiv_cycles p (.horizontal K j) a

@[simp]
theorem horizontalEquiv_symm_cycles (a : ZeroCycle X) :
    (horizontalEquiv K j p).symm (Arithmetic.cycles K j a) = cycles p a :=
  (horizontalEquiv K j p).symm_apply_eq.mpr (horizontalEquiv_cycles K j p a).symm

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)

theorem horizontalEquiv_reciprocity (a : Classes p) :
    Arithmetic.curveReciprocity K j z (horizontalEquiv K j p a).toMul =
      (reciprocity p z a).toMul :=
  congrArg Additive.toMul (curveEquiv_reciprocity p (.horizontal K j) z a)

theorem horizontalEquiv_symm_reciprocity (a : C) :
    (reciprocity p z ((horizontalEquiv K j p).symm (Additive.ofMul a))).toMul =
      Arithmetic.curveReciprocity K j z a := by
  rw [← horizontalEquiv_reciprocity K j p, ContinuousAddEquiv.apply_symm_apply]
  rfl

include j in
/-- Kerz–Schmidt 8.1 on a horizontal curve, with both missing primes and
the archimedean factors of the original group. -/
theorem arithmeticSequence_horizontal : ArithmeticSequence p z := by
  let e := horizontalEquiv K j p
  let r := (Arithmetic.curveReciprocity K j z).toMonoidHom.toAdditive
  have he : r.comp e.toAddEquiv.toAddMonoidHom = reciprocity p z :=
    AddMonoidHom.ext fun a ↦ congrArg Additive.ofMul (horizontalEquiv_reciprocity K j p z a)
  refine ⟨le_antisymm ?_ (component_le_reciprocity_ker p z), ?_⟩
  · intro a ha
    have h : (e a).toMul ∈ (Arithmetic.curveReciprocity K j z).toMonoidHom.ker := by
      rw [MonoidHom.mem_ker]
      exact (horizontalEquiv_reciprocity K j p z a).trans (congrArg Additive.toMul ha)
    rw [Arithmetic.curveReciprocity_ker] at h
    have ht : e a ∈ connectedComponent (0 : Additive C) := h
    have hh := e.symm.continuous.mapsTo_connectedComponent 0 ht
    change e.symm (e a) ∈ connectedComponent (e.symm 0) at hh
    rw [map_zero, ContinuousAddEquiv.symm_apply_apply] at hh
    exact hh
  · have hr : IsQuotientMap r := Arithmetic.isQuotientMap_curveReciprocity K j z
    rw [← he]
    exact hr.comp e.toHomeomorph.isQuotientMap

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
