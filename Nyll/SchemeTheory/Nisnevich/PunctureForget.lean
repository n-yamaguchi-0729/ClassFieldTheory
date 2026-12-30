/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturePairGerm
public import Nyll.SchemeTheory.Nisnevich.OpenSectionBoundary
public import Nyll.SchemeTheory.Nisnevich.OpenSupports

/-! # Localization on a punctured neighbourhood

Every positive-degree class can be represented with support away from
the generic point. In degree one, the kernel of forgetting the support
comes from sections on a dense open. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

variable [IsIntegral X] {P Q T : Pair x}

/-- Forget the relative support at one stage. -/
def pairForget (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (P : Pair x) (n : ℕ) : PairH F P n →+ OpenH F (P.upper ⊓ awayPoint x) n :=
  relForget F P.le n

theorem pairForget_res (i : P ≤ Q) (a : PairH F P n) :
    pairForget F Q n (pairRes F i n a) =
      openRes F (Pair.punctured_le i) n (pairForget F P n a) :=
  relForget_res (F := F) Q.le P.le i.2 (Pair.punctured_le i) a

/-- Forget supports after passage to the punctured germ. -/
def forgetPairs (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (x : X) (n : ℕ) :
    PairGerm F x n →+ Germ F x n := by
  classical
  refine AddCommGroup.DirectLimit.lift (fun P : Pair x => PairH F P n) (pairStageMap F n)
    (Germ F x n) (fun P => (germ F x P.mem n).comp (pairForget F P n)) ?_
  intro P Q i a
  exact (congrArg (germ F x Q.mem n) (pairForget_res i a)).trans
    (germ_res Q.mem i.1 (pairForget F P n a))

theorem forgetPairs_class (a : PairH F P n) :
    forgetPairs F x n (pairClass F P n a) = germ F x P.mem n (pairForget F P n a) := by
  classical
  exact AddCommGroup.DirectLimit.lift_of (G := fun P : Pair x => PairH F P n)
    (f := pairStageMap F n) (Germ F x n) (fun P => (germ F x P.mem n).comp
      (pairForget F P n)) _ P a

theorem forgetPairs_surjective [IsNoetherian X] (hd : coheight x = 2)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    Function.Surjective (forgetPairs F x (n + 1)) := by
  intro c
  obtain ⟨U, h, a, rfl⟩ := exists_germ c
  obtain ⟨A, i, ha, hc⟩ := exists_openRes_zero_of_codimension a
  have hg : genericPoint X ∈ A := by
    by_contra e
    have he := hc _ (generic_mem hd h) e
    rw [generic_coheight] at he
    exact (Nat.cast_pos.mpr (Nat.succ_pos _)).not_ge he
  let P : Pair x := ⟨U, A, h, hg, i⟩
  obtain ⟨b, hb⟩ := (openRes_eq_zero_iff i a).mp ha
  exact ⟨pairClass F P (n + 1) b, (forgetPairs_class (P := P) b).trans
    (congrArg (germ F x h (n + 1)) hb)⟩

/-- The section boundary at a pair of opens. -/
def pairSection (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (P : Pair x) :
    F.obj.obj (op (testObj P.lower)) →+ PairH F P 1 :=
  relSectionBoundary F P.le

theorem pairForget_eq_zero_iff (a : PairH F P 1) :
    pairForget F P 1 a = 0 ↔
      ∃ s : F.obj.obj (op (testObj P.lower)), pairSection F P s = a := by
  refine (relForget_eq_zero_iff (F := F) (n := 0) P.le a).trans ?_
  constructor
  · rintro ⟨b, hb⟩
    let e := cohomologyZeroEquiv (testObj P.lower) F
    exact ⟨e b, (congrArg (relBoundary F P.le 0) (e.symm_apply_apply b)).trans hb⟩
  · rintro ⟨s, rfl⟩
    exact ⟨(cohomologyZeroEquiv (testObj P.lower) F).symm s, rfl⟩

theorem forgetPairs_eq_zero_iff (hd : coheight x = 2) (a : PairGerm F x 1) :
    forgetPairs F x 1 a = 0 ↔
      ∃ (P : Pair x) (s : F.obj.obj (op (testObj P.lower))),
        pairClass F P 1 (pairSection F P s) = a := by
  constructor
  · obtain ⟨P, b, rfl⟩ := exists_pairClass hd a
    rw [forgetPairs_class, germ_eq_zero_iff]
    rintro ⟨V, hv, i, he⟩
    have h := Pair.le_shrink hv i
    have hz : pairForget F (P.shrink hv) 1 (pairRes F h 1 b) = 0 :=
      (pairForget_res h b).trans he
    obtain ⟨s, hs⟩ := (pairForget_eq_zero_iff _).mp hz
    exact ⟨_, s, (congrArg (pairClass F (P.shrink hv) 1) hs).trans (pairClass_res h b)⟩
  · rintro ⟨P, s, rfl⟩
    have h := (pairForget_eq_zero_iff (pairSection F P s)).mpr ⟨s, rfl⟩
    rw [forgetPairs_class, h, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
