/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureInterior

/-! # Relative Milnor diagonal on the puncture

The generic group with modulus is still the Milnor group of the
function field. Its diagonal in the supported groups has the
ordinary tame residues at all primes outside the boundary. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open scoped DirectSum
open Stacks.Chow RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)
    (I : X.IdealSheafData)

local notation "M" => absolute (symbolsFunctor 2) X
local notation "N" => relative (symbolsFunctor 2) I
local notation "ι" => kernel.ι (reduce (symbolsFunctor 2) I)
local notation "η" => genericPoint X
local notation "R" => X.presheaf.stalk x
local notation "J" => I.stalkIdeal x

theorem residueEquiv_supportDiagonal (a : PointH (M) (η) 0) :
    residueEquiv hd (supportDiagonal hd (M) a) =
      residues (R) (stalkFunctionEquiv x (milnorGenericEquiv X 2 a)) := by
  obtain ⟨P, s, rfl⟩ := exists_pairSection hd a
  rw [supportDiagonal_section (P := P), residueEquiv_pairSection]

variable (hi : genericPoint X ∉ I.support)

/-- Encode a function-field class by all its local contributions. -/
def diagonalSymbol : K X.functionField 2 →+ PairGerm (N) x 1 :=
  (supportDiagonal hd (N)).comp (milnorGenericRelativeEquiv I hi 2).symm.toAddMonoidHom

theorem component_diagonalSymbol (q : Branch x) (a : K X.functionField 2) :
    letI := q.dvr
    component q hd (N) 1 (diagonalSymbol hd I hi a) =
      codimOneBoundary (N) q.val ((milnorGenericRelativeEquiv I hi 2).symm a) :=
  component_supportDiagonal hd q _

theorem interiorValue_diagonalSymbol (a : K X.functionField 2) :
    interiorValue hd I (diagonalSymbol hd I hi a) =
      restrictResidues (J) (residues (R) (stalkFunctionEquiv x a)) := by
  let b := (milnorGenericRelativeEquiv I hi 2).symm a
  change restrictResidues (J) (residueEquiv hd (pairChange (ι) x 1
    (supportDiagonal hd (N) b))) = _
  rw [pairChange_diagonal, residueEquiv_supportDiagonal, ← milnorGenericRelativeEquiv_apply hi]
  exact congrArg (fun z => restrictResidues (J) (residues (R) (stalkFunctionEquiv x z)))
    ((milnorGenericRelativeEquiv I hi 2).apply_symm_apply a)

theorem forgetPairs_diagonalSymbol (a : K X.functionField 2) :
    forgetPairs (N) x 1 (diagonalSymbol hd I hi a) = 0 :=
  forgetPairs_supportDiagonal hd _

theorem forgetPairs_eq_zero_iff_symbol (b : PairGerm (N) x 1) :
    forgetPairs (N) x 1 b = 0 ↔ ∃ a, diagonalSymbol hd I hi a = b := by
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := (forgetPairs_eq_zero_iff_diagonal hd b).mp h
    obtain ⟨a, rfl⟩ := (milnorGenericRelativeEquiv I hi 2).symm.surjective c
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact forgetPairs_diagonalSymbol hd I hi a

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
