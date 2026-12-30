/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceDiagonal
public import Nyll.SchemeTheory.Nisnevich.CurveMilnor
public import Nyll.SchemeTheory.Divisors.SubschemeStalk

/-! # Boundary and interior terms on a curve with modulus -/

@[expose] public section

noncomputable section

universe u

open TopologicalSpace Order
open scoped DirectSum

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- Closed points contained in the support of the modulus. -/
abbrev Boundary := {x : closedPoints X // x.val ∈ I.support}

/-- Closed points away from the modulus. -/
abbrev Interior := {x : closedPoints X // x.val ∉ I.support}

/-- The ordinary Milnor groups of the residue fields in the interior. -/
abbrev InteriorTerms (n : ℕ) := ⨁ x : Interior I, K (X.residueField x.val.val) n

variable [IsIntegral X]

/-- Fractional Milnor classes modulo the congruence subgroup at each boundary point. -/
abbrev BoundaryTerms (n : ℕ) :=
  ∀ x : Boundary I, K X.functionField (n + 1) ⧸
    fractionCongruence X.functionField (I.stalkIdeal x.val.val) (n + 1)

/-- Impose the simultaneous boundary congruences in degree `n + 1`. -/
def boundaryDiagonal (n : ℕ) : K X.functionField (n + 1) →+ BoundaryTerms I n :=
  DVR.diagonal (fun x : Boundary I => X.presheaf.stalk x.val.val) X.functionField
    (fun x => I.stalkIdeal x.val.val) (n + 1)

@[simp]
theorem boundaryDiagonal_apply (n : ℕ) (a : K X.functionField (n + 1)) (x : Boundary I) :
    boundaryDiagonal I n a x =
      QuotientAddGroup.mk' (fractionCongruence X.functionField (I.stalkIdeal x.val.val)
        (n + 1)) a := rfl

theorem mem_boundaryDiagonal_ker_iff (n : ℕ) (a : K X.functionField (n + 1)) :
    a ∈ (boundaryDiagonal I n).ker ↔
      ∀ x : Boundary I, a ∈ fractionCongruence X.functionField (I.stalkIdeal x.val.val)
        (n + 1) := by
  rw [AddMonoidHom.mem_ker, funext_iff]
  exact forall_congr' fun _ => QuotientAddGroup.eq_zero_iff _

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
