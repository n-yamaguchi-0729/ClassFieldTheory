/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureGerm
public import Nyll.SchemeTheory.Nisnevich.OpenSequence

/-! # The punctured-germ boundary

Taking the filtered colimit of the localization sequence gives the
map from cohomology on punctured neighbourhoods to local cohomology.
Its kernel consists of classes extending across the point. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open OrderDual

/-- Boundary of the localization sequence of a point closure inside an open. -/
def localBoundary (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (x : X) (U : X.Opens) (n : ℕ) : OpenH F (U ⊓ awayPoint x) n →+ ClosureH F x U (n + 1) :=
  relBoundary F inf_le_left n

theorem localBoundary_res (i : U ≤ V) (a : OpenH F (V ⊓ awayPoint x) n) :
    localBoundary F x U n (openRes F (inf_le_inf_right _ i) n a) =
      closureRes F x i (n + 1) (localBoundary F x V n a) :=
  relBoundary_res inf_le_left inf_le_left (inf_le_inf_right (awayPoint x) i) i a

theorem localBoundary_eq_zero_iff (a : OpenH F (U ⊓ awayPoint x) n) :
    localBoundary F x U n a = 0 ↔ ∃ b, openRes F inf_le_left n b = a :=
  relBoundary_eq_zero_iff inf_le_left a

/-- The connecting map after passage to all neighbourhoods of the centre. -/
def germBoundary (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (x : X) (n : ℕ) : Germ F x n →+ PointH F x (n + 1) := by
  classical
  refine AddCommGroup.DirectLimit.lift (stage F x n) (stageMap F x n) (PointH F x (n + 1))
    (fun U => (pointClass F x (ofDual U).mem (n + 1)).comp
      (localBoundary F x (ofDual U).toOpens n)) ?_
  intro V U i a
  exact (congrArg (pointClass F x (ofDual U).mem (n + 1))
    (localBoundary_res (U := (ofDual U).toOpens) i a)).trans
      (pointClass_res (ofDual U).mem i (localBoundary F x (ofDual V).toOpens n a))

theorem germBoundary_germ (h : x ∈ U) (a : OpenH F (U ⊓ awayPoint x) n) :
    germBoundary F x n (germ F x h n a) =
      pointClass F x h (n + 1) (localBoundary F x U n a) := by
  classical
  exact AddCommGroup.DirectLimit.lift_of (G := stage F x n) (f := stageMap F x n)
    (PointH F x (n + 1)) (fun V => (pointClass F x (ofDual V).mem (n + 1)).comp
      (localBoundary F x (ofDual V).toOpens n)) _ (toDual (⟨U, h⟩ : OpenNhdsOf x)) a

theorem germBoundary_eq_zero_iff (c : Germ F x n) :
    germBoundary F x n c = 0 ↔ ∃ (U : X.Opens) (h : x ∈ U) (a : OpenH F U n),
      germ F x h n (openRes F inf_le_left n a) = c := by
  constructor
  · obtain ⟨U, h, a, rfl⟩ := exists_germ c
    rw [germBoundary_germ, pointClass_eq_zero_iff]
    rintro ⟨V, k, i, e⟩
    rw [← localBoundary_res, localBoundary_eq_zero_iff] at e
    obtain ⟨b, hb⟩ := e
    exact ⟨V, k, b, (congrArg (germ F x k n) hb).trans (germ_res k i a)⟩
  · rintro ⟨U, h, a, rfl⟩
    rw [germBoundary_germ, (localBoundary_eq_zero_iff _).mpr ⟨a, rfl⟩, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
