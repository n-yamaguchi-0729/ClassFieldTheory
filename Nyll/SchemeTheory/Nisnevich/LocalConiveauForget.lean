/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauDifferential
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauPuncture
public import Nyll.SchemeTheory.Nisnevich.OpenSupports

/-! # The last stratum of the punctured germ

For a point of codimension `r + 1`, forgetting support in codimension `r`
surjects onto cohomology of the punctured germ in all degrees at least `r`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

open Puncture (Germ germ exists_germ)

/-- Forget the support condition at a single pair of opens. -/
def pairForget (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (P : Pair x r) (n : ℕ) : PairH F P n →+ OpenH F P.upper n :=
  relForget F P.le n

theorem pairForget_res (i : P ≤ Q) (a : PairH F P n) :
    pairForget F Q n (pairRes F i n a) = openRes F i.1 n (pairForget F P n a) :=
  relForget_res Q.le P.le i.2 i.1 a

theorem pairForget_pairBoundary (a : PairH F P n) :
    pairForget F P.nextPair (n + 1) (pairBoundary F P n a) = 0 :=
  (relForget_eq_zero_iff P.nextPair.le _).mpr ⟨pairForget F P n a, rfl⟩

section

variable [NoetherianSpace X] (hd : coheight x = ((r + 1 : ℕ) : ℕ∞))

/-- From the last stratum to the cohomology of the punctured germ. -/
def toGerm (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (n : ℕ) : Layer F x r n →+ Germ F x n :=
  layerLift (fun P => (openGerm hd P.cover F n).comp (pairForget F P n))
    (fun _ Q i a => (congrArg (openGerm hd Q.cover F n) (pairForget_res i a)).trans
      (openGerm_res hd Q.cover i.1 _))

theorem toGerm_class (a : PairH F P n) :
    toGerm hd F n (layerClass F P n a) = openGerm hd P.cover F n (pairForget F P n a) :=
  layerLift_class _ _ a

theorem toGerm_class_eq_zero_iff (a : PairH F P n) :
    toGerm hd F n (layerClass F P n a) = 0 ↔
      ∃ (Q : Pair x r) (i : P ≤ Q), pairForget F Q n (pairRes F i n a) = 0 := by
  constructor
  · intro he
    rw [toGerm_class, openGerm_eq_zero_iff] at he
    obtain ⟨V, k, i, e⟩ := he
    let Q : Pair x r := ⟨V, V ⊓ P.lower, k, k.weaken.inf P.small, inf_le_left⟩
    have j : P ≤ Q := ⟨i, inf_le_right⟩
    exact ⟨Q, j, (pairForget_res j a).trans e⟩
  · rintro ⟨Q, i, e⟩
    rw [← layerClass_res i a, toGerm_class, e, map_zero]

end

variable [IsNoetherian X]

theorem exists_pairForget (h : Below x r U) (hn : r ≤ n) (a : OpenH F U n) :
    ∃ (V : X.Opens) (i : V ≤ U), Below x r V ∧ ∃ b, relForget F i n b = a := by
  obtain ⟨V, i, hv, hc⟩ := exists_openRes_zero_of_codimension a
  refine ⟨V, i, ?_, (openRes_eq_zero_iff _ _).mp hv⟩
  intro y hy e
  by_contra he
  exact e.not_ge ((Nat.cast_le.mpr hn).trans (hc y (h y hy e) he))

theorem toGerm_surjective (hd : coheight x = ((r + 1 : ℕ) : ℕ∞))
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (hn : r ≤ n) :
    Function.Surjective (toGerm hd F n) := by
  intro c
  obtain ⟨U, h, a, rfl⟩ := exists_germ c
  have k := Below.puncture hd h
  obtain ⟨V, i, hv, b, rfl⟩ := exists_pairForget k.weaken hn a
  let Q : Pair x r := ⟨_, V, k, hv, i⟩
  exact ⟨layerClass F Q n b, (toGerm_class hd (P := Q) (F := F) (n := n) b).trans
    (openGerm_puncture hd h _)⟩

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
