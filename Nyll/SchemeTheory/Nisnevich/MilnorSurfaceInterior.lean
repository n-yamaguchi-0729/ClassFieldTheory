/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceElimination
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceSupportSplit
public import Nyll.SchemeTheory.Nisnevich.MilnorCurveApproximation

/-! # The interior presentation on a separated normal curve

A relation at the boundary is a congruence class. A relation in the
interior is a tame residue. Simultaneous approximation eliminates the
boundary components, leaving exactly the residues of Milnor classes
satisfying the prescribed congruences.
-/

@[expose] public section

noncomputable section

universe u

open TopologicalSpace Order
open scoped DirectSum

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormal X]
    (hd : height (genericPoint X) = 1) (I : X.IdealSheafData)
    (hi : genericPoint X ∉ I.support) (n : ℕ)

/-- The interior components of the finite family of tame residues of a Milnor class. -/
def interiorResidues : K X.functionField (n + 1) →+ InteriorTerms I n :=
  (restrictSum (fun x : closedPoints X => K (X.residueField x.val) n)
    (fun x => x.val ∉ I.support)).comp (curveResidues hd n)

theorem interiorResidues_apply (a : K X.functionField (n + 1)) (x : Interior I) :
    let := dvr_closedPoint hd x.val
    interiorResidues hd I n a x = stalkResidue x.val.val n a :=
  curveResidues_apply hd x.val a

/-- The relation map with both the boundary and the interior coordinates. -/
def relativeRelations : K X.functionField (n + 1) →+ BoundaryTerms I n × InteriorTerms I n :=
  (boundaryDiagonal I n).prod (interiorResidues hd I n)

theorem relativeRelations_apply (a : K X.functionField (n + 1)) :
    relativeRelations hd I n a = (boundaryDiagonal I n a, interiorResidues hd I n a) := rfl

/-- The subgroup of relations after the boundary terms have been eliminated. -/
def interiorRelations : AddSubgroup (InteriorTerms I n) :=
  (boundaryDiagonal I n).ker.map (interiorResidues hd I n)

theorem mem_interiorRelations_iff (b : InteriorTerms I n) :
    b ∈ interiorRelations hd I n ↔
      ∃ a : K X.functionField (n + 1),
        (∀ x : Boundary I, a ∈ fractionCongruence X.functionField (I.stalkIdeal x.val.val)
          (n + 1)) ∧ interiorResidues hd I n a = b := by
  rw [interiorRelations, AddSubgroup.mem_map]
  exact exists_congr fun _ => and_congr_left' (mem_boundaryDiagonal_ker_iff I n _)

variable [X.IsSeparated]

/-- The interior-only presentation and its comparison to the full quotient. -/
def relativeInteriorPresentation :
    (InteriorTerms I n ⧸ interiorRelations hd I n) ≃+
      (BoundaryTerms I n × InteriorTerms I n) ⧸ (relativeRelations hd I n).range :=
  eliminateBoundaryEquiv _ _ (boundaryDiagonal_surjective hd I hi n)

@[simp]
theorem relativeInteriorPresentation_mk (b : InteriorTerms I n) :
    relativeInteriorPresentation hd I hi n (QuotientAddGroup.mk b) =
      QuotientAddGroup.mk (0, b) := rfl

theorem relativeInteriorPresentation_symm_mk (a : K X.functionField (n + 1))
    (b : InteriorTerms I n) :
    (relativeInteriorPresentation hd I hi n).symm
      (QuotientAddGroup.mk (boundaryDiagonal I n a, b)) =
        QuotientAddGroup.mk (b - interiorResidues hd I n a) :=
  eliminateBoundaryEquiv_symm_mk _ _ _ _ _

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
