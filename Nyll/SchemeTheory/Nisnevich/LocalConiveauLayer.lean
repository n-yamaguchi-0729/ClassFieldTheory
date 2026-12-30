/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauPair
public import Nyll.SchemeTheory.Nisnevich.PunctureGerm

/-! # Cohomology of a codimension stratum near a point -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

section

variable (F)

/-- Cohomology of the larger open supported off the smaller open. -/
def PairH (P : Pair x r) (n : ℕ) : Type (u + 1) := RelH F P.le n

instance pairH_addCommGroup (P : Pair x r) (n : ℕ) : AddCommGroup (PairH F P n) :=
  inferInstanceAs (AddCommGroup (RelH F P.le n))

/-- Restriction on a pair of opens, allowing a larger support. -/
def pairRes (i : P ≤ Q) (n : ℕ) : PairH F P n →+ PairH F Q n :=
  relRes F Q.le P.le i.2 i.1 n

theorem pairRes_id (a : PairH F P n) : pairRes F (le_refl P) n a = a :=
  relRes_id (F := F) P.le a

theorem pairRes_comp (i : P ≤ Q) (j : Q ≤ T) (a : PairH F P n) :
    pairRes F j n (pairRes F i n a) = pairRes F (i.trans j) n a :=
  relRes_comp (F := F) T.le Q.le P.le j.2 j.1 i.2 i.1 a

/-- Transition maps indexed by pairs. -/
abbrev pairStageMap (n : ℕ) (P Q : Pair x r) (i : P ≤ Q) :=
  pairRes F i n

theorem pairStage_directed (x : X) (r n : ℕ) :
    DirectedSystem (fun P : Pair x r => PairH F P n) (fun P Q i => pairStageMap F n P Q i) where
  map_self _ a := pairRes_id F a
  map_map _ _ _ i j a := pairRes_comp F i j a

open Classical in
/-- Supported classes between consecutive strata near `x`. -/
def Layer (x : X) (r n : ℕ) : Type (u + 1) :=
  AddCommGroup.DirectLimit (fun P : Pair x r => PairH F P n) (pairStageMap F n)

instance layer_addCommGroup (x : X) (r n : ℕ) : AddCommGroup (Layer F x r n) := by
  classical
  exact inferInstanceAs
    (AddCommGroup (AddCommGroup.DirectLimit (fun P : Pair x r => PairH F P n) (pairStageMap F n)))

/-- Map one relative group into the direct limit. -/
def layerClass (P : Pair x r) (n : ℕ) : PairH F P n →+ Layer F x r n := by
  classical
  exact AddCommGroup.DirectLimit.of (fun P : Pair x r => PairH F P n) (pairStageMap F n) P

end

theorem layerClass_res (i : P ≤ Q) (a : PairH F P n) :
    layerClass F Q n (pairRes F i n a) = layerClass F P n a := by
  classical
  exact AddCommGroup.DirectLimit.of_f (G := fun P : Pair x r => PairH F P n)
    (f := pairStageMap F n) i a

theorem exists_layerClass (c : Layer F x r n) :
    ∃ (P : Pair x r) (a : PairH F P n), layerClass F P n a = c := by
  classical
  have : Nonempty (Pair x r) := ⟨Pair.finite (Below.top _ _) ∅⟩
  change AddCommGroup.DirectLimit (fun P : Pair x r => PairH F P n) (pairStageMap F n) at c
  induction c using AddCommGroup.DirectLimit.induction_on with
  | _ P a => exact ⟨P, a, rfl⟩

theorem layerClass_eq_zero_iff (P : Pair x r) (a : PairH F P n) :
    layerClass F P n a = 0 ↔ ∃ (Q : Pair x r) (i : P ≤ Q), pairRes F i n a = 0 := by
  classical
  constructor
  · intro he
    have := pairStage_directed F x r n
    exact AddCommGroup.DirectLimit.of.zero_exact (G := fun P : Pair x r => PairH F P n)
      (f := pairStageMap F n) P a he
  · rintro ⟨Q, i, hi⟩
    rw [← layerClass_res i a, hi, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
