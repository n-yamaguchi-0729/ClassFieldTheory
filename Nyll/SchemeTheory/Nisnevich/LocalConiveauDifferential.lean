/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauLayer

/-! # Connecting morphisms for the local codimension filtration

At a pair of opens we first forget the support, then take the boundary
for the inclusion of the larger open into the whole scheme. This is
compatible with shrinking both members of the pair.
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

section

variable {A : Type*} [AddCommGroup A]
    (f : ∀ P : Pair x r, PairH F P n →+ A)
    (hf : ∀ (P Q : Pair x r) (i : P ≤ Q) a, f Q (pairRes F i n a) = f P a)

/-- Extend a compatible family of maps out of pairs to the whole stratum. -/
def layerLift : Layer F x r n →+ A := by
  classical
  exact AddCommGroup.DirectLimit.lift (fun P : Pair x r => PairH F P n) (pairStageMap F n)
    A f hf

theorem layerLift_class (a : PairH F P n) :
    layerLift f hf (layerClass F P n a) = f P a := by
  classical
  exact AddCommGroup.DirectLimit.lift_of (G := fun P : Pair x r => PairH F P n)
    (f := pairStageMap F n) A f hf P a

end

/-- The connecting map at one pair. -/
def pairBoundary (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (P : Pair x r)
    (n : ℕ) : PairH F P n →+ PairH F P.nextPair (n + 1) :=
  (relBoundary F P.nextPair.le n).comp (relForget F P.le n)

theorem pairBoundary_res (i : P ≤ Q) (a : PairH F P n) :
    pairBoundary F Q n (pairRes F i n a) =
      pairRes F (Pair.nextPair_mono i) (n + 1) (pairBoundary F P n a) :=
  (congrArg (relBoundary F Q.nextPair.le n)
    (relForget_res (F := F) Q.le P.le i.2 i.1 a)).trans
      (relBoundary_res Q.nextPair.le P.nextPair.le i.1 le_rfl _)

theorem pairBoundary_pairBoundary (a : PairH F P n) :
    pairBoundary F P.nextPair (n + 1) (pairBoundary F P n a) = 0 := by
  have h : relForget F P.nextPair.le (n + 1) (pairBoundary F P n a) = 0 :=
    (relForget_eq_zero_iff _ _).mpr ⟨relForget F P.le n a, rfl⟩
  exact (congrArg (relBoundary F P.nextPair.nextPair.le (n + 1)) h).trans (map_zero _)

/-- Differential of bidegree `(1,1)` for the stratum and cohomological indices. -/
def differential (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (x : X)
    (r n : ℕ) : Layer F x r n →+ Layer F x (r + 1) (n + 1) :=
  layerLift (fun P => (layerClass F P.nextPair (n + 1)).comp (pairBoundary F P n))
    (fun _ _ i a => (congrArg (layerClass F _ _) (pairBoundary_res i a)).trans
      (layerClass_res (Pair.nextPair_mono i) _))

theorem differential_class (a : PairH F P n) :
    differential F x r n (layerClass F P n a) =
      layerClass F P.nextPair (n + 1) (pairBoundary F P n a) :=
  layerLift_class _ _ a

theorem differential_differential (a : Layer F x r n) :
    differential F x (r + 1) (n + 1) (differential F x r n a) = 0 := by
  obtain ⟨P, b, rfl⟩ := exists_layerClass a
  rw [differential_class, differential_class, pairBoundary_pairBoundary, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
