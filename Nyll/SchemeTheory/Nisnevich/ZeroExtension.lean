/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.UniqueLifts
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-! # Extension by zero across an étale neighbourhood -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}} {U V W : X.Etale}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {T : X.Etale}

/-- A section on an étale neighbourhood, zero on the overlap with the
given open subset, extends uniquely by zero. -/
theorem existsUnique_zeroExtension (f : V ⟶ U) [IsOpenImmersion f.left] (j : T ⟶ U)
    (hj : UniqueFieldLifts j.left (Set.range f.left)ᶜ) (b : F.obj.obj (op T))
    (hb : ∀ t : T.left, j.left t ∈ Set.range f.left → AgreeAtPoint F t b 0) :
    ∃! a : F.obj.obj (op U), F.obj.map f.op a = 0 ∧ F.obj.map j.op a = b := by
  let Y : Bool → X.Etale
    | false => V
    | true => T
  let p : ∀ i, Y i ⟶ U
    | false => f
    | true => j
  let c : ∀ i, F.obj.obj (op (Y i))
    | false => 0
    | true => b
  have hcover : Sieve.ofArrows Y p ∈ X.smallNisnevichTopology U := by
    apply mem_smallNisnevichTopology_iff.mpr
    intro x
    by_cases hx : x ∈ Set.range f.left
    · exact ⟨_, _, Sieve.ofArrows_mk Y p false, exists_open_lift_at_point f x hx⟩
    · refine ⟨_, _, Sieve.ofArrows_mk Y p true,
        (hj (U.left.fromSpecResidueField x) ?_).exists⟩
      rintro _ ⟨t, rfl⟩
      exact (congrArg (fun q => q ∈ (Set.range f.left)ᶜ)
        (fromSpecResidueField_apply x t)).mpr hx
  let P : X.Etaleᵒᵖ ⥤ Type (u + 1) := F.obj ⋙ CategoryTheory.forget AddCommGrpCat.{u + 1}
  have hcross (W : X.Etale) (i : W ⟶ V) (k : W ⟶ T) (e : i ≫ f = k ≫ j) :
      F.obj.map i.op 0 = F.obj.map k.op b := by
    rw [map_zero]
    symm
    apply map_eq_zero_of_agreeAtPoint
    intro w
    apply hb
    exact ⟨i.left w, congrArg (fun a : W ⟶ U => a.left w) e⟩
  have hcomp : Presieve.Arrows.Compatible P p c := by
    intro a d W i k e
    cases a <;> cases d
    · change F.obj.map i.op 0 = F.obj.map k.op 0
      rw [map_zero, map_zero]
    · exact hcross W i k e
    · exact (hcross W k i e.symm).symm
    · exact overlap_of_uniqueFieldLifts f j hj b hb i k e
  have hs : Presieve.IsSheafFor P (Presieve.ofArrows Y p) := by
    apply (Presieve.isSheafFor_iff_generate _).mpr
    exact (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose _ (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj F).property _ hcover
  obtain ⟨a, ha, hu⟩ := (Presieve.isSheafFor_arrows_iff P p).mp hs c hcomp
  refine ⟨a, ⟨ha false, ha true⟩, fun a' ha' => hu a' ?_⟩
  rintro (_ | _)
  · exact ha'.1
  · exact ha'.2

end AlgebraicGeometry.Scheme.Nisnevich
