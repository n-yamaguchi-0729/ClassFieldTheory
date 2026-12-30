/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.OpenSequence

/-! # Disjoint supports split in all degrees

For opens `A` and `B` covering `U`, the groups with supports in their
complements sum directly to the group with support outside `A ⊓ B`.
This follows from localization for the triple and excision. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

private theorem split_of_kernel {P Q R S : Type*}
    [AddCommGroup P] [AddCommGroup Q] [AddCommGroup R] [AddCommGroup S]
    (i : P →+ R) (j : Q →+ R) (r : R →+ S)
    (hi : Function.Injective i) (hj : Function.Bijective (fun y => r (j y)))
    (hr : ∀ z, r z = 0 ↔ ∃ x, i x = z) :
    Function.Bijective (fun t : P × Q => i t.1 + j t.2) := by
  have h (x : P) : r (i x) = 0 := (hr _).mpr ⟨_, rfl⟩
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ he
    change i x + j y = i x' + j y' at he
    have he' := congrArg r he
    rw [map_add, map_add, h, h, zero_add, zero_add] at he'
    have : y = y' := hj.injective he'
    subst y'
    exact Prod.ext (hi (add_right_cancel he)) rfl
  intro z
  obtain ⟨y, hy⟩ := hj.surjective (r z)
  have hz : r (z - j y) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr hy.symm)
  obtain ⟨x, hx⟩ := (hr _).mp hz
  exact ⟨(x, y), eq_sub_iff_add_eq.mp hx⟩

variable {X : Scheme.{u}} {A B C U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

private theorem restrict_after_enlarge_bijective
    (h : A ≤ U) (k : B ≤ U) (p : C ≤ A) (q : C ≤ B)
    (e : A ⊓ B ≤ C) (w : U ≤ A ⊔ B)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    Function.Bijective (fun y : RelH F k n => relRes F p (p.trans h) le_rfl h n
      (relRes F (p.trans h) k q le_rfl n y)) := by
  have he : (fun y : RelH F k n => relRes F p (p.trans h) le_rfl h n
      (relRes F (p.trans h) k q le_rfl n y)) = relRes F p k q h n :=
    funext fun y => relRes_comp _ _ _ _ _ _ _ y
  rw [he]
  exact relRes_bijective_of_excision p k q h e w F n

/-- The map given by enlarging the two disjoint supports and adding is
bijective. Here `C` is the intersection of `A` and `B`. -/
theorem relRes_disjoint_bijective (h : A ≤ U) (k : B ≤ U) (p : C ≤ A) (q : C ≤ B)
    (e : A ⊓ B ≤ C) (w : U ≤ A ⊔ B)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    Function.Bijective (fun t : RelH F h n × RelH F k n =>
      relRes F (p.trans h) h p le_rfl n t.1 + relRes F (p.trans h) k q le_rfl n t.2) := by
  apply split_of_kernel _ _ (relRes F p (p.trans h) le_rfl h n)
  · have hi := (restrict_after_enlarge_bijective k h q p
      ((inf_comm B A).le.trans e) (w.trans (sup_comm A B).le) F n).injective
    exact fun _ _ hx => hi (congrArg (relRes F q (p.trans h) le_rfl k n) hx)
  · exact restrict_after_enlarge_bijective h k p q e w F n
  · exact relRes_eq_zero_iff p h

/-- A class vanishing on the intersection is a sum of two classes,
one vanishing on each open of the cover. -/
theorem openH_eq_add_of_disjoint (h : A ≤ U) (k : B ≤ U) (w : U ≤ A ⊔ B)
    (a : OpenH F U n) (ha : openRes F (inf_le_left.trans h : A ⊓ B ≤ U) n a = 0) :
    ∃ (b : RelH F h n) (c : RelH F k n), relForget F h n b + relForget F k n c = a := by
  obtain ⟨d, hd⟩ := (openRes_eq_zero_iff _ _).mp ha
  obtain ⟨⟨b, c⟩, rfl⟩ :=
    (relRes_disjoint_bijective h k inf_le_left inf_le_right le_rfl w F n).surjective d
  refine ⟨b, c, ?_⟩
  simp only [map_add, relForget_res, openRes_id] at hd
  exact hd

end AlgebraicGeometry.Scheme.Nisnevich
