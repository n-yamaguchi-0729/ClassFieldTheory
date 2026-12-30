/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SupportRestriction
public import Nyll.SchemeTheory.Nisnevich.ClosedSupports

/-! # Enlarging the open on which a class vanishes

A maximal vanishing open need not be the union of all vanishing opens.
We can enlarge an open, however, if the *supported* lift of a class
vanishes on a neighbourhood of a new point. This uses excision. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V W : X.Etale}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {T : X.Etale} {n : ℕ}

/-- A supported class vanishes on some Zariski neighbourhood of a point. -/
def VanishesAt (f : V ⟶ U) (x : U.left) (a : supported f F n) : Prop :=
  ∃ (T : X.Etale) (j : T ⟶ U), IsOpenImmersion j.left ∧ x ∈ Set.range j.left ∧
    resSupport F f j n a = 0

theorem VanishesAt.of_open (f : V ⟶ U) (j : T ⟶ U) [IsOpenImmersion j.left]
    (a : supported f F n) {y : T.left}
    (h : VanishesAt (pullback.snd f j) y (resSupport F f j n a)) :
    VanishesAt f (j.left y) a := by
  obtain ⟨W, k, hk, ⟨w, hw⟩, ha⟩ := h
  refine ⟨W, k ≫ j, inferInstanceAs (IsOpenImmersion (k.left ≫ j.left)),
    ⟨w, ?_⟩, resSupport_zero_comp f j k a ha⟩
  exact congrArg j.left hw

theorem exists_larger_vanishing_open (D : U.left.Opens)
    (a : supported (openInclusion U D) F n) {x : U.left} (hx : x ∉ D)
    (h : VanishesAt (openInclusion U D) x a) :
    ∃ B : U.left.Opens, D < B ∧
      res F (openInclusion U B) n (forgetSupport F (openInclusion U D) n a) = 0 := by
  obtain ⟨T, j, hj, hmem, hzero⟩ := h
  let B := D ⊔ j.left.opensRange
  have he : Set.range (openInclusion U B).left ∩
      (Set.range (openInclusion U D).left)ᶜ ⊆ Set.range j.left := by
    rw [range_openInclusion, range_openInclusion]
    rintro z ⟨hz, hn⟩
    exact Or.resolve_left hz hn
  refine ⟨B, lt_of_le_not_ge le_sup_left (fun hle => hx (hle (Or.inr hmem))), ?_⟩
  have hb := resSupport_zero_of_excision (openInclusion U D) (openInclusion U B) j
    (uniqueFieldLifts_of_open j.left he) a hzero
  exact (forgetSupport_map _ _ (pullback.fst (openInclusion U D) (openInclusion U B)) _
    pullback.condition a).symm.trans
      ((congrArg (forgetSupport F _ n) hb).trans (map_zero _))

/-- Cohomology of the empty test object is trivial in all degrees. -/
theorem cohomology_empty [IsEmpty U.left] (a : cohomology U F n) : a = 0 := by
  let P := (free X.smallNisnevichTopology).obj U
  have he : 𝟙 P = 0 := by
    apply (sections U P).injective
    exact sections_ext_at_residueFields fun x => isEmptyElim x
  exact (pull_id a).symm.trans ((congrArg (fun f : P ⟶ P => pull f F n a) he).trans
    (pull_zero a))

theorem res_empty (a : cohomology U F n) : res F (openInclusion U ⊥) n a = 0 := by
  have : IsEmpty (openTest U ⊥).left := ⟨fun x => x.property⟩
  exact cohomology_empty _

theorem exists_maximal_vanishing_open [TopologicalSpace.NoetherianSpace U.left]
    (a : cohomology U F n) :
    ∃ D : U.left.Opens, res F (openInclusion U D) n a = 0 ∧
      ∀ B : U.left.Opens, D < B → res F (openInclusion U B) n a ≠ 0 := by
  let S : Set U.left.Opens := {D | res F (openInclusion U D) n a = 0}
  obtain ⟨D, hD, hm⟩ := wellFounded_gt.has_min S ⟨⊥, res_empty a⟩
  exact ⟨D, hD, fun B hb hz => hm B hz hb⟩

end AlgebraicGeometry.Scheme.Nisnevich
