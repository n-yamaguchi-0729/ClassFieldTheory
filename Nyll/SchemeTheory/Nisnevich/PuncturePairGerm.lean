/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturePair

/-! # The direct limit of supported cohomology on punctured neighbourhoods

Both opens in the pair shrink. We do not fix the support, since every
closed subset missing the generic point should be allowed. -/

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

section

variable (F)

/-- Cohomology of a punctured neighbourhood supported off the smaller open. -/
def PairH (P : Pair x) (n : ℕ) : Type (u + 1) := RelH F P.le n

instance pairH_addCommGroup (P : Pair x) (n : ℕ) : AddCommGroup (PairH F P n) :=
  inferInstanceAs (AddCommGroup (RelH F P.le n))

/-- Restriction on the punctured neighbourhood, allowing a larger support. -/
def pairRes (i : P ≤ Q) (n : ℕ) : PairH F P n →+ PairH F Q n :=
  relRes F Q.le P.le i.2 (Pair.punctured_le i) n

theorem pairRes_id (a : PairH F P n) : pairRes F (le_refl P) n a = a :=
  relRes_id (F := F) P.le a

theorem pairRes_comp (i : P ≤ Q) (j : Q ≤ T) (a : PairH F P n) :
    pairRes F j n (pairRes F i n a) = pairRes F (i.trans j) n a :=
  relRes_comp (F := F) T.le Q.le P.le j.2 (Pair.punctured_le j) i.2 (Pair.punctured_le i) a

/-- Transition maps indexed by pairs. -/
abbrev pairStageMap (n : ℕ) (P Q : Pair x) (i : P ≤ Q) :=
  pairRes F i n

theorem pairStage_directed (x : X) (n : ℕ) :
    DirectedSystem (fun P : Pair x => PairH F P n) (fun P Q i => pairStageMap F n P Q i) where
  map_self _ a := pairRes_id F a
  map_map _ _ _ i j a := pairRes_comp F i j a

open Classical in
/-- Supported classes on a punctured neighbourhood of `x`, up to shrinking. -/
def PairGerm (x : X) (n : ℕ) : Type (u + 1) :=
  AddCommGroup.DirectLimit (fun P : Pair x => PairH F P n) (pairStageMap F n)

instance pairGerm_addCommGroup (x : X) (n : ℕ) : AddCommGroup (PairGerm F x n) := by
  classical
  exact inferInstanceAs
    (AddCommGroup (AddCommGroup.DirectLimit (fun P : Pair x => PairH F P n) (pairStageMap F n)))

/-- Map one relative group into the direct limit. -/
def pairClass (P : Pair x) (n : ℕ) : PairH F P n →+ PairGerm F x n := by
  classical
  exact AddCommGroup.DirectLimit.of (fun P : Pair x => PairH F P n) (pairStageMap F n) P

end

theorem pairClass_res (i : P ≤ Q) (a : PairH F P n) :
    pairClass F Q n (pairRes F i n a) = pairClass F P n a := by
  classical
  exact AddCommGroup.DirectLimit.of_f (G := fun P : Pair x => PairH F P n)
    (f := pairStageMap F n) i a

theorem exists_pairClass (hd : coheight x = 2) (c : PairGerm F x n) :
    ∃ (P : Pair x) (a : PairH F P n), pairClass F P n a = c := by
  classical
  have : Nonempty (Pair x) := ⟨Pair.finite hd (U := ⊤) trivial ∅⟩
  change AddCommGroup.DirectLimit (fun P : Pair x => PairH F P n) (pairStageMap F n) at c
  induction c using AddCommGroup.DirectLimit.induction_on with
  | _ P a => exact ⟨P, a, rfl⟩

theorem pairClass_eq_zero_iff (P : Pair x) (a : PairH F P n) :
    pairClass F P n a = 0 ↔ ∃ (Q : Pair x) (i : P ≤ Q), pairRes F i n a = 0 := by
  classical
  constructor
  · intro he
    have := pairStage_directed F x n
    exact AddCommGroup.DirectLimit.of.zero_exact (G := fun P : Pair x => PairH F P n)
      (f := pairStageMap F n) P a he
  · rintro ⟨Q, i, hi⟩
    rw [← pairClass_res i a, hi, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
