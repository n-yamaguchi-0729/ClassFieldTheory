/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureDiagonalPull
public import Nyll.SchemeTheory.Nisnevich.PunctureProjectionPull
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePointedFamilies

/-! # Étale pullback on the interior of a relative puncture

A component at an interior branch pulls back by extension of the
residue field. This follows by lifting just its image component to a
rational symbol and applying étale compatibility of the tame residue. -/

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

variable {P : X.Etale} {D : P.left.Opens} {y : P.left}
    [IsIntegral X] [IsIntegral P.left] (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

local notation "f" => schemeMap P
local notation "L" => I.comap (schemeMap P)
local notation "lh" => generic_not_mem_comap I hi P
local notation "N" => relative (symbolsFunctor 2) I
local notation "M" => relative (symbolsFunctor 2) (I.comap (schemeMap P))
local notation "t" => restrictRelativeIso P (symbolsFunctor 2) I

section Coordinate

variable [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)

theorem term_interiorValue (q : Branch x) (h : q.val ∉ I.support)
    (b : PairGerm (N) x 1) :
    letI := q.dvr
    Branch.term I (interiorValue hd I b) q h =
      codimOneInteriorEquiv I q.val h 1 (component q hd (N) 1 b) := by
  let := q.dvr
  rw [Branch.term, interiorValue_prime, Branch.unitEquiv_apply, AddEquiv.symm_apply_apply]
  rfl

theorem term_diagonalSymbol (q : Branch x) (h : q.val ∉ I.support)
    (a : K X.functionField 2) :
    letI := q.dvr
    Branch.term I (interiorValue hd I (diagonalSymbol hd I hi a)) q h = stalkResidue q.val 1 a := by
  let := q.dvr
  rw [term_interiorValue, component_diagonalSymbol]
  exact codimOneInteriorEquiv_apply I hi q.val h a

end Coordinate

variable [IsNoetherian X] [IsNormal X] [IsNoetherian P.left] [IsNormal P.left]
    (c : PointExcision (schemeMap P) (schemeMap P y) y)
    (hd : coheight (schemeMap P y) = 2) (he : coheight y = 2)

omit [IsNormal X] [IsNormal P.left] in
theorem noBoundary_pairPull (b : PairGerm (N) ((f) y) 1) (hb : NoBoundary hd I b) :
    NoBoundary he (L) (pairPull (t) c 1 b) := by
  intro q h
  rw [IdealSheafData.support_comap] at h
  exact component_pairPull_eq_zero (t) c hd he q b (hb (q.map (f)) h)

include hi in
theorem term_pairPull (q : Branch y) (h : q.val ∉ (L).support)
    (b : PairGerm (N) ((f) y) 1) :
    Branch.term (L) (interiorValue he (L) (pairPull (t) c 1 b)) q h =
      Branch.pullUnit (f) q rfl
        (Branch.term I (interiorValue hd I b) (q.map (f)) (Branch.map_notMem (f) I q h)) := by
  let p := q.map (f)
  let := q.dvr
  let : IsDiscreteValuationRing (X.presheaf.stalk ((f) q.val)) := p.dvr
  obtain ⟨a, ha⟩ := exists_component_diagonalSymbol hd I hi p (component p hd (N) 1 b)
  have eq := component_pairPull_congr (t) c hd he q ha
  have hp := Branch.map_notMem (f) I q h
  rw [term_interiorValue, ← eq, ← term_interiorValue (L) he q h,
    pairPull_diagonalSymbol I hi c hd he, term_diagonalSymbol, term_interiorValue I hd p hp, ← ha,
    ← term_interiorValue I hd p hp, term_diagonalSymbol]
  exact stalkResidue_pullback (f) q.val 1 a

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
