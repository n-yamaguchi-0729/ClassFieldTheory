/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.ChowDegree

/-! # Pushforward on classes of degree zero -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ChowZero

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] (q : Y ⟶ Spec (.of k)) [IsProper q]
    (f : X ⟶ Y) [IsProper f] (h : f ≫ q = p)

/-- Proper pushforward restricts to the kernel of the degree. -/
def pushZero : (degree p).ker →+ (degree q).ker :=
  ((push p q f h).comp (degree p).ker.subtype).codRestrict _
    (fun a ↦ (degree_push p q f h a.val).trans a.property)

/-- On underlying cycles the map is still proper pushforward. -/
theorem pushZero_val (a : (degree p).ker) :
    (pushZero p q f h a).val = push p q f h a.val := rfl

/-- A surjective pushforward also reaches every degree-zero class. -/
theorem pushZero_surjective (hs : Function.Surjective (push p q f h)) :
    Function.Surjective (pushZero p q f h) := by
  intro a
  obtain ⟨b, hb⟩ := hs a.val
  have h0 : degree p b = 0 := by
    rw [← degree_push p q f h, hb]
    exact a.property
  exact ⟨⟨b, h0⟩, Subtype.ext hb⟩

/-- If pushforward is injective, so is its restriction. -/
theorem pushZero_injective (hi : Function.Injective (push p q f h)) :
    Function.Injective (pushZero p q f h) :=
  fun _ _ he ↦ Subtype.ext (hi (congrArg Subtype.val he))

end AlgebraicGeometry.ChowZero
