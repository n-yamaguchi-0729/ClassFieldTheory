/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Moduli supported off an open subscheme -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HigherDimensionalClassFieldTheory.KatoSaito

variable {X : Scheme.{u}}

variable (U : X.Opens)

/-- Ideals on a compactification whose restriction to the open is the unit
ideal. On a locally noetherian scheme these are coherent. -/
abbrev Modulus := {I : X.IdealSheafData // I.comap U.ι = ⊤}

/-- The support criterion for an admissible ideal. -/
theorem isModulus_iff (I : X.IdealSheafData) :
    I.comap U.ι = ⊤ ↔ ∀ x ∈ U, x ∉ I.support := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap,
    ← SetLike.coe_set_eq, TopologicalSpace.Closeds.coe_preimage, TopologicalSpace.Closeds.coe_bot,
    Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x.val x.property⟩

/-- The empty boundary is admissible on every compactification. -/
def trivialModulus : Modulus U := ⟨⊤, Scheme.IdealSheafData.comap_top U.ι⟩

/-- The product of ideals is a common refinement, including the case of
overlapping moduli. -/
def joint (I J : Modulus U) : Modulus U :=
  ⟨I.val * J.val, (isModulus_iff U _).mpr fun x hx =>
    fun h => h.elim ((isModulus_iff U _).mp I.property x hx)
      ((isModulus_iff U _).mp J.property x hx)⟩

theorem joint_le_left (I J : Modulus U) : joint U I J ≤ I :=
  fun _ => Ideal.mul_le_left

theorem joint_le_right (I J : Modulus U) : joint U I J ≤ J :=
  fun _ => Ideal.mul_le_right

theorem directed_moduli : Directed (· ≤ ·) (id : (Modulus U)ᵒᵈ → (Modulus U)ᵒᵈ) :=
  fun i j => ⟨joint U i j, joint_le_left U i j, joint_le_right U i j⟩

end HigherDimensionalClassFieldTheory.KatoSaito
