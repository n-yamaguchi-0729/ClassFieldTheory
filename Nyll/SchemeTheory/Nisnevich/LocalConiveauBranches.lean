/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauGlobal
public import Nyll.SchemeTheory.Nisnevich.PunctureGeneration

/-! # Comparing curve supports on a puncture with the first positive stratum -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

open DirectSum

open Puncture (Germ)

variable [IsIntegral X] [NoetherianSpace X] (hd : coheight x = 2)

theorem toGerm_includePoint_branch (p : Stratum x 1) (a : PointH F p.val n) :
    toGerm (r := 1) hd F n (includePoint p F n a) =
      Puncture.forgetPairs F x n (Puncture.includeBranch hd p F n a) := by
  let q : Puncture.Branch x := p
  obtain ⟨U, h, b, he⟩ := Puncture.exists_singleClass hd q a
  have h₁ := Below.puncture (r := 2) hd h
  have e : pointClass F p.val (p.mem h₁) n b = a := he
  refine (congrArg (fun z => toGerm (r := 1) hd F n (includePoint p F n z)) e.symm).trans ?_
  refine (congrArg (toGerm (r := 1) hd F n) (includePoint_class p h₁ b)).trans ?_
  refine (toGerm_singleClass (r := 1) hd p h b).trans ?_
  refine Eq.symm ?_
  refine (congrArg (fun z => Puncture.forgetPairs F x n (Puncture.includeBranch hd q F n z))
    he.symm).trans ?_
  refine (congrArg (Puncture.forgetPairs F x n) (Puncture.includeBranch_class hd q h b)).trans ?_
  exact Puncture.forgetPairs_class (P := Puncture.Pair.single hd h q) (F := F) (n := n) b

theorem termsToGerm_branchSum (a : Terms F x 1 n) :
    termsToGerm (r := 1) hd F n a =
      Puncture.forgetPairs F x n (Puncture.branchSum hd F n a) := by
  classical
  induction a using DirectSum.induction_on with
  | zero =>
    exact (map_zero (termsToGerm (r := 1) hd F n)).trans
      (map_zero ((Puncture.forgetPairs F x n).comp (Puncture.branchSum hd F n))).symm
  | of p b =>
    refine (termsToGerm_of (r := 1) hd p b).trans ?_
    refine (toGerm_includePoint_branch hd p b).trans ?_
    exact congrArg (Puncture.forgetPairs F x n) (Puncture.branchSum_of hd p b).symm
  | add a b ha hb =>
    rw [map_add, ha, hb]
    exact ((congrArg (Puncture.forgetPairs F x n) (map_add (Puncture.branchSum hd F n) a b)).trans
      (map_add _ _ _)).symm

theorem termsToGerm_branchEquiv (a : Puncture.PairGerm F x n) :
    termsToGerm (r := 1) hd F n ((Puncture.branchEquiv hd F n).symm a) =
      Puncture.forgetPairs F x n a :=
  (termsToGerm_branchSum hd _).trans (congrArg (Puncture.forgetPairs F x n)
    ((Puncture.branchEquiv hd F n).apply_symm_apply a))

theorem residue_includeBranch (p : Puncture.Branch x) (a : PointH F p.val n) :
    residue (r := 1) hd p F n a = Puncture.germBoundary F x n
      (Puncture.forgetPairs F x n (Puncture.includeBranch hd p F n a)) :=
  congrArg (Puncture.germBoundary F x n) (toGerm_includePoint_branch hd p a)

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
