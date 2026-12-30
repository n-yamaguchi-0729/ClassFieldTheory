/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.OpenCohomology

/-! # The localization sequence on the opens of a scheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {A B C U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

theorem relForget_res (h : A ≤ U) (k : B ≤ V) (i : A ≤ B) (j : U ≤ V) (a : RelH F k n) :
    relForget F h n (relRes F h k i j n a) = openRes F j n (relForget F k n a) :=
  forgetSupport_map _ _ _ _ _ a

theorem relBoundary_res (h : A ≤ U) (k : B ≤ V) (i : A ≤ B) (j : U ≤ V)
    (a : OpenH F B n) :
    relBoundary F h n (openRes F i n a) = relRes F h k i j (n + 1) (relBoundary F k n a) :=
  connecting_map _ _ _ _ _ a

theorem openRes_eq_zero_iff (h : A ≤ U) (a : OpenH F U n) :
    openRes F h n a = 0 ↔ ∃ b, relForget F h n b = a :=
  res_eq_zero_iff (testMap h) a

theorem relForget_eq_zero_iff (h : A ≤ U) (a : RelH F h (n + 1)) :
    relForget F h (n + 1) a = 0 ↔ ∃ b, relBoundary F h n b = a :=
  forgetSupport_eq_zero_iff (testMap h) a

theorem relBoundary_eq_zero_iff (h : A ≤ U) (a : OpenH F A n) :
    relBoundary F h n a = 0 ↔ ∃ b, openRes F h n b = a :=
  connecting_eq_zero_iff (testMap h) a

theorem relRes_eq_zero_iff (h : A ≤ B) (k : B ≤ U) (a : RelH F (h.trans k) n) :
    relRes F h (h.trans k) le_rfl k n a = 0 ↔ ∃ b, relRes F (h.trans k) k h le_rfl n b = a := by
  simp only [relRes, testMap_id]
  exact restrict_support_eq_zero_iff _ _ _ (testMap_comp h k) a

/-- Excision for pairs of opens with the same locally closed support. -/
theorem relRes_bijective_of_excision
    (h : A ≤ U) (k : B ≤ V) (i : A ≤ B) (j : U ≤ V)
    (hA : U ⊓ B ≤ A) (hV : V ≤ U ⊔ B)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    Function.Bijective (relRes F h k i j n) := by
  apply supportMap_bijective_of_excision
  · intro t ht
    rw [mem_range_testMap] at ht ⊢
    rw [testMap_ι_apply] at ht
    exact hA ⟨t.property, ht⟩
  · apply uniqueFieldLifts_of_open
    intro v hv
    rw [mem_range_testMap]
    have hnot : V.ι v ∉ B := fun h' => hv ((mem_range_testMap k v).mpr h')
    exact Or.resolve_right (hV v.property) hnot

end AlgebraicGeometry.Scheme.Nisnevich
