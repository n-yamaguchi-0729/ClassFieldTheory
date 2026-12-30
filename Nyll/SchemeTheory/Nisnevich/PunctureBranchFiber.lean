/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureBranchTerms
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePointedFamilies

/-! # The branches of an étale chart above one base branch

A function on one branch pulls back to a sum over the finitely many
branches in its fibre. In geometric coordinates the term is given
by extending the residue field of the generic point of the curve. -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}

open scoped DirectSum
open Stacks.Chow RingMilnor RingMilnor.Surface

namespace Branch

variable {Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] {y : Y}
    (I : X.IdealSheafData) (p : Branch (f y)) (h : p.val ∉ I.support)

local notation "L" => I.comap f
local notation "B" => IdealSheafData.stalkIdeal (I.comap f) y

include h in
theorem over_notMem (q : Branch y) (e : map f q = p) : q.val ∉ (L).support := by
  rw [IdealSheafData.support_comap]
  exact show (map f q).val ∉ I.support from e.symm ▸ h

theorem pullUnit_term_putTerm (q : Branch y) (e : map f q = p)
    (hq : q.val ∉ (L).support) (a : K (X.residueField p.val) 1) :
    pullUnit f q rfl (term I (putTerm I p h a) (map f q) (map_notMem f I q hq)) =
      pullUnit f q e a := by
  subst p
  rw [term_putTerm]

variable [IsNoetherian Y]

/-- Sum of the extended branch functions over branches mapping to one fixed divisor. -/
def fiberTerms (a : K (X.residueField p.val) 1) : BranchTerms (B) :=
  letI : Fintype {q : Branch y // map f q = p} := (finite_map f p).fintype
  ∑ q : {q : Branch y // map f q = p},
    putTerm (L) q.val (over_notMem f I p h q.val q.property) (pullUnit f q.val q.property a)

theorem term_fiberTerms (q : Branch y) (hq : q.val ∉ (L).support)
    (a : K (X.residueField p.val) 1) :
    term (L) (fiberTerms f I p h a) q hq =
      pullUnit f q rfl (term I (putTerm I p h a) (map f q) (map_notMem f I q hq)) := by
  classical
  let : Fintype {r : Branch y // map f r = p} := (finite_map f p).fintype
  rw [← termHom_apply, fiberTerms, map_sum]
  by_cases e : map f q = p
  · let r : {r : Branch y // map f r = p} := ⟨q, e⟩
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
    · exact (term_putTerm (L) q hq _).trans (pullUnit_term_putTerm f I p h q e hq a).symm
    · intro s _ hs
      exact term_putTerm_ne (L) s.val _ q hq (Subtype.val_injective.ne hs) _
  · rw [term_putTerm_ne I p h _ _ (Ne.symm e), map_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    exact term_putTerm_ne (L) s.val _ q hq (fun he => e (he ▸ s.property)) _

end Branch

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
