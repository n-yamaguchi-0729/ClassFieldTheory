/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PointCohomology

/-! # Cohomology on punctured Zariski neighbourhoods

The puncture of a neighbourhood of `x` removes the entire closure of
`x`. We take the direct limit over the neighbourhoods before comparing
these groups to the ones with support. -/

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

section

variable (F)

/-- Cohomology after removing the point closure from a neighbourhood. -/
abbrev stage (x : X) (n : ℕ) (U : (OpenNhdsOf x)ᵒᵈ) :=
  OpenH F ((ofDual U).toOpens ⊓ awayPoint x) n

/-- Restrictions in the punctured system. -/
abbrev stageMap (x : X) (n : ℕ) (U V : (OpenNhdsOf x)ᵒᵈ) (h : U ≤ V) :
    stage F x n U →+ stage F x n V :=
  openRes F (inf_le_inf_right (awayPoint x) h) n

theorem stage_directed (x : X) (n : ℕ) :
    DirectedSystem (stage F x n) (fun U V h => stageMap F x n U V h) where
  map_self _ a := openRes_id a
  map_map _ _ _ _ _ a := openRes_comp _ _ a

open Classical in
/-- The direct limit of cohomology on punctured neighbourhoods. -/
def Germ (x : X) (n : ℕ) : Type (u + 1) :=
  AddCommGroup.DirectLimit (stage F x n) (stageMap F x n)

instance germ_addCommGroup (x : X) (n : ℕ) : AddCommGroup (Germ F x n) := by
  classical
  exact inferInstanceAs (AddCommGroup (AddCommGroup.DirectLimit (stage F x n) (stageMap F x n)))

/-- A representative on one punctured neighbourhood. -/
def germ (x : X) (h : x ∈ U) (n : ℕ) :
    OpenH F (U ⊓ awayPoint x) n →+ Germ F x n := by
  classical
  exact AddCommGroup.DirectLimit.of (stage F x n) (stageMap F x n)
    (toDual (⟨U, h⟩ : OpenNhdsOf x))

end

theorem germ_res (h : x ∈ U) (i : U ≤ V) (a : OpenH F (V ⊓ awayPoint x) n) :
    germ F x h n (openRes F (inf_le_inf_right (awayPoint x) i) n a) =
      germ F x (i h) n a := by
  classical
  exact AddCommGroup.DirectLimit.of_f (G := stage F x n) (f := stageMap F x n)
    (i := toDual (⟨V, i h⟩ : OpenNhdsOf x)) (j := toDual (⟨U, h⟩ : OpenNhdsOf x)) i a

theorem exists_germ (c : Germ F x n) :
    ∃ (U : X.Opens) (h : x ∈ U) (a : OpenH F (U ⊓ awayPoint x) n), germ F x h n a = c := by
  classical
  change AddCommGroup.DirectLimit (stage F x n) (stageMap F x n) at c
  induction c using AddCommGroup.DirectLimit.induction_on with
  | _ V a => exact ⟨(ofDual V).toOpens, (ofDual V).mem, a, rfl⟩

theorem germ_eq_zero_iff (h : x ∈ U) (a : OpenH F (U ⊓ awayPoint x) n) :
    germ F x h n a = 0 ↔
      ∃ (V : X.Opens) (_ : x ∈ V) (i : V ≤ U),
        openRes F (inf_le_inf_right (awayPoint x) i) n a = 0 := by
  classical
  constructor
  · intro he
    have := stage_directed F x n
    obtain ⟨W, i, hi⟩ := AddCommGroup.DirectLimit.of.zero_exact
      (G := stage F x n) (f := stageMap F x n)
      (toDual (⟨U, h⟩ : OpenNhdsOf x)) a he
    exact ⟨(ofDual W).toOpens, (ofDual W).mem, i, hi⟩
  · rintro ⟨V, hv, i, hi⟩
    rw [← germ_res hv i a, hi, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
