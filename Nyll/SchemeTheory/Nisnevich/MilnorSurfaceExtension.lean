/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceSupportSplit

/-! # Extension by zero for interior sums -/

@[expose] public section

noncomputable section

universe u v

open scoped DirectSum

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

variable {ι : Type u} (A : ι → Type v) [∀ i, AddCommGroup (A i)]
    {P Q T : ι → Prop} (h : ∀ i, P i → Q i)

open scoped Classical in
/-- Extend a finite family by zero to a larger set of indices. -/
def extendSum : (⨁ i : Subtype P, A i.val) →+ ⨁ i : Subtype Q, A i.val where
  toFun a := by
    let f (i : Subtype Q) : A i.val := if hp : P i.val then a ⟨i.val, hp⟩ else 0
    have hs : {i | f i ≠ 0}.Finite := by
      refine (a.support.finite_toSet.image (fun i => (⟨i.val, h i.val i.property⟩ : Subtype Q)))
        |>.subset ?_
      intro i hi
      by_cases hp : P i.val
      · refine ⟨⟨i.val, hp⟩, DFinsupp.mem_support_iff.mpr ?_, rfl⟩
        exact fun he => hi ((dite_eq_left hp).trans he)
      exact (hi (dite_eq_right hp)).elim
    exact (⟨f, Trunc.mk ⟨hs.toFinset.val, fun _ => or_iff_not_imp_right.mpr
      (fun hn => hs.mem_toFinset.mpr hn)⟩⟩ : Π₀ i : Subtype Q, A i.val)
  map_zero' := by
    apply DirectSum.ext
    intro i
    by_cases hi : P i.val
    · exact dite_eq_left hi
    · exact dite_eq_right hi
  map_add' a b := by
    apply DirectSum.ext
    intro i
    change (if hp : P i.val then a ⟨i.val, hp⟩ + b ⟨i.val, hp⟩ else (0 : A i.val)) =
      (if hp : P i.val then a ⟨i.val, hp⟩ else (0 : A i.val)) +
        (if hp : P i.val then b ⟨i.val, hp⟩ else (0 : A i.val))
    split
    · rfl
    · exact (zero_add _).symm

theorem extendSum_apply (a : ⨁ i : Subtype P, A i.val) (i : Subtype Q) (hp : P i.val) :
    extendSum A h a i = a ⟨i.val, hp⟩ := by
  classical
  exact dite_eq_left hp

theorem extendSum_apply_zero (a : ⨁ i : Subtype P, A i.val) (i : Subtype Q) (hp : ¬ P i.val) :
    extendSum A h a i = 0 := by
  classical
  exact dite_eq_right hp

theorem extendSum_injective : Function.Injective (extendSum A h) := by
  intro a b hab
  apply DirectSum.ext
  intro i
  let j : Subtype Q := ⟨i.val, h _ i.property⟩
  have e := extendSum_apply A h a j i.property
  rw [hab, extendSum_apply _ _ _ j i.property] at e
  exact e.symm

theorem extendSum_id (a : ⨁ i : Subtype P, A i.val) :
    extendSum A (fun i => id (α := P i)) a = a := by
  apply DirectSum.ext
  intro i
  exact extendSum_apply A _ a i i.property

theorem extendSum_comp (g : ∀ i, Q i → T i) (a : ⨁ i : Subtype P, A i.val) :
    extendSum A g (extendSum A h a) = extendSum A (fun i hp => g i (h i hp)) a := by
  apply DirectSum.ext
  intro i
  by_cases hq : Q i.val
  · rw [extendSum_apply _ _ _ _ hq]
    by_cases hp : P i.val
    · rw [extendSum_apply _ _ _ _ hp]
      exact extendSum_apply A h a ⟨i.val, hq⟩ hp
    · rw [extendSum_apply_zero _ _ _ _ hp]
      exact extendSum_apply_zero A h a ⟨i.val, hq⟩ hp
  · rw [extendSum_apply_zero _ _ _ _ hq, extendSum_apply_zero _ _ _ _ (fun hp => hq (h _ hp))]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
