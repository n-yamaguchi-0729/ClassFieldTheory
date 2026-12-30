/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDivisorForget
public import Nyll.SchemeTheory.Nisnevich.PunctureRelativeDiagonal
public import Nyll.SchemeTheory.Nisnevich.PunctureApproximation
public import Nyll.SchemeTheory.Nisnevich.PunctureInteriorLift

/-! # Clearing the modulus components of a punctured germ

At each prime of the boundary the local class is represented by a
rational symbol. The approximation theorem for the finitely many
boundary primes gives one symbol representing all these classes.
Subtracting its diagonal leaves only interior components. -/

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

variable (hi : genericPoint X ∉ I.support)

theorem component_diagonalSymbol_eq_zero_iff (q : Branch x) (h : q.val ∈ I.support)
    (a : K X.functionField 2) :
    component q hd (N) 1 (diagonalSymbol hd I hi a) = 0 ↔ a ∈ stalkCongruence I q.val 2 := by
  let := q.dvr
  rw [component_diagonalSymbol]
  exact codimOneRelative_eq_zero_iff I hi q.val h (by decide : 0 < 2) a

theorem noBoundary_diagonalSymbol_iff (a : K X.functionField 2) :
    NoBoundary hd I (diagonalSymbol hd I hi a) ↔
      stalkFunctionEquiv x a ∈ (modulusMap (J) 2).ker := by
  rw [mem_modulusMap_iff]
  exact forall_congr' fun q => forall_congr' fun h =>
    component_diagonalSymbol_eq_zero_iff hd I hi q h a

theorem exists_component_diagonalSymbol (q : Branch x) (b : PointH (N) q.val 1) :
    ∃ a, component q hd (N) 1 (diagonalSymbol hd I hi a) = b := by
  let := q.dvr
  obtain ⟨a, ha⟩ := codimOneRelative_surjective_all I hi q.val 1 b
  exact ⟨a, (component_diagonalSymbol hd I hi q a).trans ha⟩

theorem exists_sub_diagonalSymbol (b : PairGerm (N) x 1) :
    ∃ a, NoBoundary hd I (b - diagonalSymbol hd I hi a) := by
  choose v hv using fun q : Branch x =>
    exists_component_diagonalSymbol hd I hi q (component q hd (N) 1 b)
  obtain ⟨a, ha⟩ := exists_boundary_approximation I hi fun q _ => v q
  refine ⟨a, ?_⟩
  intro q h
  have eq := (component_diagonalSymbol_eq_zero_iff hd I hi q h (a - v q)).mpr (ha q h)
  rw [map_sub, map_sub, hv] at eq
  rw [map_sub, sub_eq_zero]
  exact (sub_eq_zero.mp eq).symm

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
