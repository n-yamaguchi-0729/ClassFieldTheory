/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.TableBounds

/-! # Finite partition by splitting weights and marking patterns -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k I ι : Type*} [Field k] {S : I → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra k (S i)] [∀ i, Algebra k[X] (S i)] [∀ i, IsScalarTower k k[X] (S i)]
variable {T : I → Type*} [∀ i, CommRing (T i)] [∀ i, Algebra k (T i)]
  [∀ i, Algebra k[X] (T i)] [∀ i, IsScalarTower k k[X] (T i)]
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, Algebra k (F i)]
  {P : ∀ i, AffinePair k (S i) (T i) (F i)}
  {b : ∀ i, (P i).SplitBasis ι}
variable {A : Type*} [CommRing A] [Algebra k A] [Algebra k[X] A]
  [∀ i, Algebra A (S i)] [∀ i, IsScalarTower k A (S i)] [∀ i, IsScalarTower k[X] A (S i)]
variable {B : Type*} [CommRing B] [Algebra k B] [Algebra k[X] B]
  [∀ i, Algebra B (T i)] [∀ i, IsScalarTower k B (T i)] [∀ i, IsScalarTower k[X] B (T i)]
variable {J : Type*} {m : J → ∀ i, S i →ₐ[k] k}

universe v

/-- A finite partition may be checked on arbitrary subfamilies with a
common label. -/
theorem finite_of_common_label {I : Type v} {L : Type*} [Finite L] (tag : I → L)
    (h : ∀ (Z : Type v) (f : Z → I), Function.Injective f →
      (∀ i j, tag (f i) = tag (f j)) → Finite Z) : Finite I := by
  have hf (l : L) : Finite {i // tag i = l} :=
    h _ Subtype.val Subtype.val_injective fun i j ↦ i.property.trans j.property.symm
  let g : I → Σ l, {i // tag i = l} := fun i ↦ ⟨tag i, i, rfl⟩
  exact Finite.of_injective g fun i j he ↦ congrArg (fun z ↦ z.2.val) he

/-- Finite marked families with any splitting weights up to a common bound. -/
theorem finite_marked_families [Finite ι] [Finite J] [∀ i, FormallyEtale A (S i)]
    [∀ i, FormallySmooth B (T i)] [Module.Finite k[X] A] [Module.Finite k[X] B]
    (hc : CompatibleBase P A B) {W : ℕ} (hw : ∀ i j, (b i).w j ≤ W)
    (hm : ∀ j, FixedMark A (m j))
    (he : ∀ i l, Determined (fun j ↦ m j i) ((P i).sections ((b i).w l)) ((b i).b l))
    (hd : ∀ i j, Nonempty (S i ≃ₐ[A] S j) → i = j) : Finite I := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k[X]) (M := A)
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := k[X]) (M := B)
  let tag (i : I) : (ι → Fin (W + 1)) × Set (J × ι) × Set (J × ι) :=
    ⟨fun l ↦ ⟨(b i).w l, Nat.lt_succ_of_le (hw i l)⟩,
      {p | m p.1 i ((b i).b p.2) = 0}, {p | m p.1 i ((b i).b p.2) = 1}⟩
  apply finite_of_common_label tag
  intro Z f hf htag
  cases isEmpty_or_nonempty Z with
  | inl h => infer_instance
  | inr h =>
    obtain ⟨z⟩ := h
    have hc' : CompatibleBase (fun a ↦ P (f a)) A B := by
      constructor
      · intro x
        obtain ⟨n, y, hy⟩ := hc.left x
        exact ⟨n, y, fun a ↦ hy (f a)⟩
      · intro y
        obtain ⟨n, x, hx⟩ := hc.right y
        exact ⟨n, x, fun a ↦ hx (f a)⟩
    have hp (a : Z) : (b (f a)).w = (b (f z)).w := by
      funext l
      exact congrArg (fun q ↦ (q.1 l).val) (htag a z)
    have hq (a : Z) (j : ι) : (b (f a)).w j ≤ W := hw _ _
    apply finite_frames (b := fun a ↦ b (f a)) (m := fun j a ↦ m j (f a))
      s.finite_toSet t.finite_toSet hs ht
      (hc'.left_table (b := fun a ↦ b (f a)) hq _)
      (hc'.right_table (b := fun a ↦ b (f a)) hq _) hc'.clears hp
    · intro j x
      obtain ⟨c, hx⟩ := hm j x
      exact ⟨c, fun a ↦ hx (f a)⟩
    · intro a l j h₀ x
      rcases h₀ with h₀ | h₀
      · rw [h₀]
        change (j, l) ∈ (tag (f x)).2.1
        rw [htag x a]
        exact h₀
      · rw [h₀]
        change (j, l) ∈ (tag (f x)).2.2
        rw [htag x a]
        exact h₀
    · intro a l
      rw [← hp a]
      exact he _ _
    · exact fun a a' h' ↦ hf (hd _ _ h')

end Algebra.CurveCovers
