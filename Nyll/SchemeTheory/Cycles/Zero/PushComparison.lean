/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.DegreeZero

/-! # Testing proper pushforward on the group of degree-zero classes -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.ChowZero

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] (q : Y ⟶ Spec (.of k)) [IsProper q]
    (f : X ⟶ Y) [IsProper f] (h : f ≫ q = p)

/-- Every class in the kernel of proper pushforward has degree zero. -/
theorem push_injective_iff_pushZero :
    Function.Injective (push p q f h) ↔ Function.Injective (pushZero p q f h) := by
  refine ⟨pushZero_injective p q f h, fun hi ↦ ?_⟩
  apply (injective_iff_map_eq_zero (push p q f h)).mpr
  intro a ha
  have hd : degree p a = 0 := by rw [← degree_push p q f h, ha, map_zero]
  have he : pushZero p q f h ⟨a, hd⟩ = 0 := Subtype.ext ha
  exact congrArg Subtype.val (hi (he.trans (map_zero _).symm))

/-- When the source has a cycle of degree one, lifting a class amounts to
lifting its difference from the pushforward of a class of the same degree. -/
theorem push_surjective_iff_pushZero (hp : Function.Surjective (degree p)) :
    Function.Surjective (push p q f h) ↔ Function.Surjective (pushZero p q f h) := by
  refine ⟨pushZero_surjective p q f h, fun hs b ↦ ?_⟩
  obtain ⟨a, ha⟩ := hp (degree q b)
  have hd : degree q (b - push p q f h a) = 0 := by
    rw [map_sub, degree_push, ha, sub_self]
  obtain ⟨c, hc⟩ := hs ⟨b - push p q f h a, hd⟩
  have he : push p q f h c.val = b - push p q f h a := congrArg Subtype.val hc
  refine ⟨c.val + a, ?_⟩
  rw [map_add, he, sub_add_cancel]

/-- With a degree-one cycle on the source, proper pushforward is an
isomorphism if and only if it is so on degree-zero classes. -/
theorem push_bijective_iff_pushZero (hp : Function.Surjective (degree p)) :
    Function.Bijective (push p q f h) ↔ Function.Bijective (pushZero p q f h) :=
  and_congr (push_injective_iff_pushZero p q f h) (push_surjective_iff_pushZero p q f h hp)

end AlgebraicGeometry.ChowZero
