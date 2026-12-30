/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureRelativeBoundary
public import Nyll.SchemeTheory.Nisnevich.PuncturePairPull
public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceRestriction

/-! # Pullback of the relative diagonal

The generic value of a section with modulus restricts by extension
of the function field. Consequently the simultaneous boundary on
all prime divisors commutes with étale pullback. -/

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

theorem relativeValue_restrict (h : genericPoint P.left ∈ D) {d : ℕ}
    (s : (relative (symbolsFunctor d) I).obj.obj (op (openTest P D))) :
    milnorGenericRelativeEquiv (L) (lh) d
      (genericSection (relative (symbolsFunctor d) (L)) D h
        ((restrictRelativeIso P (symbolsFunctor d) I).hom.hom.app (op (testObj D)) s)) =
      relativeValue I P h d s := by
  let e := restrictRelativeIso P (symbolsFunctor d) I
  let m := (restrictSheaf P).map (kernel.ι (reduce (symbolsFunctor d) I))
  let a := restrictAbsoluteIso P (symbolsFunctor d)
  let b := kernel.ι (reduce (symbolsFunctor d) (I.comap P.hom))
  have he : b.hom.app (op (testObj D)) (e.hom.hom.app (op (testObj D)) s) =
      a.hom.hom.app (op (testObj D)) (m.hom.app (op (testObj D)) s) :=
    congrArg (fun g => g.hom.app (op (testObj D)) s) (restrictRelativeIso_ι P (symbolsFunctor d) I)
  rw [milnorGenericRelativeEquiv_apply, genericSection_natural]
  refine congrArg (milnorGenericEquiv P.left d) ?_
  exact (congrArg (genericSection (absolute (symbolsFunctor d) P.left) D h) he).trans
    (genericSection_natural a.hom h (m.hom.app (op (testObj D)) s)).symm

variable [IsNoetherian X] [IsNormal X] [IsNoetherian P.left] [IsNormal P.left]
    (c : PointExcision (schemeMap P) (schemeMap P y) y)
    (hd : coheight (schemeMap P y) = 2) (he : coheight y = 2)

theorem pairPull_diagonalSymbol (a : K X.functionField 2) :
    pairPull (t) c 1 (diagonalSymbol hd I hi a) =
      diagonalSymbol he (L) (lh) (pullField P 2 a) := by
  obtain ⟨Q, s, hs⟩ := exists_pairSection hd ((milnorGenericRelativeEquiv I hi 2).symm a)
  rw [diagonalSymbol, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, ← hs,
    supportDiagonal_section (P := Q), pairPull_section, ← supportDiagonal_section he,
    diagonalSymbol, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  apply congrArg (supportDiagonal he (M))
  apply (milnorGenericRelativeEquiv (L) (lh) 2).injective
  rw [AddEquiv.apply_symm_apply]
  refine (relativeValue_restrict I hi (Q.chart c).generic
    ((N).obj.map (toOpen P le_rfl).op s)).trans ?_
  refine (relativeValue_toOpen_generic I hi P le_rfl (Q.chart c).generic Q.generic s).trans ?_
  rw [hs, AddEquiv.apply_symm_apply]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
