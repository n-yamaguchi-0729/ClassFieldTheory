/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.DirectSum.Module

/-! # Splitting finitely many boundary terms from a direct sum -/

@[expose] public section

noncomputable section

universe u v

open scoped DirectSum

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

variable {ι : Type u} (A : ι → Type v) [∀ i, AddCommGroup (A i)] (P : ι → Prop)

open scoped Classical in
/-- Restrict a family with finite support to a subtype. -/
def restrictSum : (⨁ i, A i) →+ ⨁ i : Subtype P, A i.val :=
  DFinsupp.subtypeDomainAddMonoidHom A P

@[simp]
theorem restrictSum_apply (a : ⨁ i, A i) (i : Subtype P) :
    restrictSum A P a i = a i.val := rfl

variable [Finite (Subtype P)]

open scoped Classical in
/-- Join the finite boundary coordinates and the remaining supported family. -/
def joinSum (a : (∀ i : Subtype P, A i.val) × (⨁ i : {i // ¬ P i}, A i.val)) :
    ⨁ i, A i := by
  let b : Π₀ i : {i // ¬ P i}, A i.val := a.2
  let f (i : ι) := if h : P i then a.1 ⟨i, h⟩ else b ⟨i, h⟩
  have hs : {i | f i ≠ 0}.Finite := by
    refine ((Set.finite_range (fun i : Subtype P => i.val)).union
      (b.support.finite_toSet.image (fun i => i.val))).subset ?_
    intro i hi
    by_cases h : P i
    · exact Or.inl ⟨⟨i, h⟩, rfl⟩
    · refine Or.inr ⟨⟨i, h⟩, DFinsupp.mem_support_iff.mpr ?_, rfl⟩
      exact fun he => hi ((dite_eq_right h).trans he)
  exact (⟨f, Trunc.mk ⟨hs.toFinset.val, fun _ => or_iff_not_imp_right.mpr
    (fun h => hs.mem_toFinset.mpr h)⟩⟩ : Π₀ i, A i)

open scoped Classical in
/-- A direct sum with a distinguished finite set of indices is the
product on that set times the direct sum on its complement. -/
def splitSum : (⨁ i, A i) ≃+
    (∀ i : Subtype P, A i.val) × (⨁ i : {i // ¬ P i}, A i.val) where
  toFun a := (fun i => a i.val, restrictSum A (fun i => ¬ P i) a)
  invFun := joinSum A P
  map_add' a b := Prod.ext rfl (map_add _ a b)
  left_inv a := by
    apply DirectSum.ext
    intro i
    by_cases h : P i
    · exact dite_eq_left h
    · exact dite_eq_right h
  right_inv a := by
    apply Prod.ext
    · funext i
      exact dite_eq_left i.property
    · apply DirectSum.ext
      intro i
      exact dite_eq_right i.property

theorem splitSum_fst (a : ⨁ i, A i) (i : Subtype P) :
    (splitSum A P a).1 i = a i.val := rfl

theorem splitSum_snd (a : ⨁ i, A i) (i : {i // ¬ P i}) :
    (splitSum A P a).2 i = a i.val := rfl

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
