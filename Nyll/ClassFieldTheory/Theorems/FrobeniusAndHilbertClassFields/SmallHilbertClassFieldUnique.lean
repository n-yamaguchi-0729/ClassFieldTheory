module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.IsSmallHilbertClassField

/-!
# Uniqueness of the small Hilbert class field inside a separable closure

The maximality condition determines an actual intermediate field, not merely
an isomorphism class.  It does not distinguish a unique field automorphism.
-/

public section

noncomputable section

namespace ClassFieldTheory

universe u

/-- Two small Hilbert class fields inside the same separable closure are
equal as intermediate fields. -/
theorem smallHilbertClassFields_eq
    (K : Type u) [Field K] [NumberField K]
    (E F : FiniteAbelianExtension K)
    (hE : IsSmallHilbertClassField E)
    (hF : IsSmallHilbertClassField F) :
    E.val = F.val := by
  have hEF : E.val ≤ F.val := by
    obtain ⟨f⟩ := hF.2 E hE.1
    let σ : E →ₐ[K] SeparableClosure K := F.val.val.comp f
    have hσ : σ.fieldRange = E.val := AlgHom.fieldRange_of_normal σ
    rw [← hσ]
    intro x hx
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    exact (f y).property
  have hFE : F.val ≤ E.val := by
    obtain ⟨f⟩ := hE.2 F hF.1
    let σ : F →ₐ[K] SeparableClosure K := E.val.val.comp f
    have hσ : σ.fieldRange = F.val := AlgHom.fieldRange_of_normal σ
    rw [← hσ]
    intro x hx
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    exact (f y).property
  exact le_antisymm hEF hFE

end ClassFieldTheory
