/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.ClosureSupport
public import Mathlib.Algebra.Colimit.Module

/-! # Nisnevich cohomology with support at a point

The group at a not necessarily closed point is the direct limit over
all its Zariski neighbourhoods. Each stage uses support in the
intersection of the neighbourhood with the point closure. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order OrderDual

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {A B C U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ} {x : X}

section

variable (F)

/-- The system indexed by open neighbourhoods ordered by reverse inclusion. -/
abbrev pointStage (x : X) (n : ℕ) (V : (OpenNhdsOf x)ᵒᵈ) :=
  ClosureH F x (ofDual V).toOpens n

/-- The transition maps of the local cohomology system. -/
abbrev pointStageMap (x : X) (n : ℕ) (V W : (OpenNhdsOf x)ᵒᵈ) (h : V ≤ W) :
    pointStage F x n V →+ pointStage F x n W :=
  closureRes F x h n

theorem pointStage_directed (x : X) (n : ℕ) :
    DirectedSystem (pointStage F x n) (fun V W h => pointStageMap F x n V W h) where
  map_self _ a := closureRes_id a
  map_map _ _ _ _ _ a := closureRes_comp _ _ a

open Classical in
/-- The local cohomology group at a point of the scheme. -/
def PointH (x : X) (n : ℕ) : Type (u + 1) :=
  AddCommGroup.DirectLimit (pointStage F x n) (pointStageMap F x n)

instance pointH_addCommGroup (x : X) (n : ℕ) : AddCommGroup (PointH F x n) := by
  classical
  exact inferInstanceAs
    (AddCommGroup (AddCommGroup.DirectLimit (pointStage F x n) (pointStageMap F x n)))

/-- A representative on an open neighbourhood defines a local class. -/
def pointClass (x : X) (h : x ∈ U) (n : ℕ) : ClosureH F x U n →+ PointH F x n := by
  classical
  exact AddCommGroup.DirectLimit.of (pointStage F x n) (pointStageMap F x n)
    (toDual (⟨U, h⟩ : OpenNhdsOf x))

end

theorem pointClass_res (h : x ∈ U) (i : U ≤ V) (a : ClosureH F x V n) :
    pointClass F x h n (closureRes F x i n a) = pointClass F x (i h) n a := by
  classical
  exact AddCommGroup.DirectLimit.of_f (G := pointStage F x n) (f := pointStageMap F x n)
    (i := toDual (⟨V, i h⟩ : OpenNhdsOf x)) (j := toDual (⟨U, h⟩ : OpenNhdsOf x)) i a

theorem exists_pointClass (c : PointH F x n) :
    ∃ (U : X.Opens) (h : x ∈ U) (a : ClosureH F x U n), pointClass F x h n a = c := by
  classical
  change AddCommGroup.DirectLimit (pointStage F x n) (pointStageMap F x n) at c
  induction c using AddCommGroup.DirectLimit.induction_on with
  | _ V a => exact ⟨(ofDual V).toOpens, (ofDual V).mem, a, rfl⟩

theorem pointClass_eq_zero_iff (h : x ∈ U) (a : ClosureH F x U n) :
    pointClass F x h n a = 0 ↔
      ∃ (V : X.Opens) (_ : x ∈ V) (i : V ≤ U), closureRes F x i n a = 0 := by
  classical
  constructor
  · intro he
    have := pointStage_directed F x n
    obtain ⟨W, i, hi⟩ := AddCommGroup.DirectLimit.of.zero_exact
      (G := pointStage F x n) (f := pointStageMap F x n)
      (toDual (⟨U, h⟩ : OpenNhdsOf x)) a he
    exact ⟨(ofDual W).toOpens, (ofDual W).mem, i, hi⟩
  · rintro ⟨V, hv, i, hi⟩
    rw [← pointClass_res hv i a, hi, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich
