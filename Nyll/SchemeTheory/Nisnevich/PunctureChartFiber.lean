/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureBranchFiber
public import Nyll.SchemeTheory.Nisnevich.PunctureChartExtension

/-! # The fibre formula for compatibility of chart characters

The comparison of two branch characters can be checked separately
on every interior divisor. In the chart this amounts to summing
the values on all branches over that divisor. -/

@[expose] public section

noncomputable section

universe u v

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

variable [IsNoetherian X] [IsNormal X] [IsNoetherian P.left] [IsNormal P.left]
    (c : PointExcision (schemeMap P) (schemeMap P y) y)
    (hd : coheight (schemeMap P y) = 2) (he : coheight y = 2)

variable {C : Type v} [AddCommGroup C]

local notation "A" => I.stalkIdeal ((schemeMap P) y)
local notation "B" => IdealSheafData.stalkIdeal (I.comap (schemeMap P)) y

include hi in
theorem chartBranchPull_putTerm (p : Branch ((f) y)) (h : p.val ∉ I.support)
    (a : K (X.residueField p.val) 1) :
    chartBranchPull I c hd he (Branch.putTerm I p h a) = Branch.fiberTerms (f) I p h a := by
  apply Branch.term_ext (L)
  intro q hq
  rw [term_chartBranchPull I hi c hd he, Branch.term_fiberTerms]

include hi in
theorem comp_chartBranchPull_iff (φ : BranchTerms (A) →+ C) (ψ : BranchTerms (B) →+ C) :
    ψ.comp (chartBranchPull I c hd he) = φ ↔
      ∀ (p : Branch ((f) y)) (h : p.val ∉ I.support) (a : K (X.residueField p.val) 1),
        ψ (Branch.fiberTerms (f) I p h a) = φ (Branch.putTerm I p h a) := by
  constructor
  · rintro rfl p h a
    rw [AddMonoidHom.comp_apply, chartBranchPull_putTerm I hi c hd he]
  · intro e
    apply Branch.hom_ext I
    intro p h a
    rw [AddMonoidHom.comp_apply, chartBranchPull_putTerm I hi c hd he, e]

include hi in
theorem comp_chartBranchPull_iff_sum (φ : BranchTerms (A) →+ C) (ψ : BranchTerms (B) →+ C) :
    ψ.comp (chartBranchPull I c hd he) = φ ↔
      ∀ (p : Branch ((f) y)) (h : p.val ∉ I.support) (a : K (X.residueField p.val) 1),
        letI : Fintype {q : Branch y // q.map (f) = p} := (Branch.finite_map (f) p).fintype
        (∑ q : {q : Branch y // q.map (f) = p},
          ψ (Branch.putTerm (L) q.val (Branch.over_notMem (f) I p h q.val q.property)
            (Branch.pullUnit (f) q.val q.property a))) = φ (Branch.putTerm I p h a) := by
  rw [comp_chartBranchPull_iff I hi c hd he]
  exact forall_congr' fun p => forall_congr' fun h => forall_congr' fun a =>
    (congrArg (· = φ (Branch.putTerm I p h a)) (map_sum ψ _ _)).to_iff

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
