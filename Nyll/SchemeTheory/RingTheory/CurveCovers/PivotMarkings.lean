/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.LinearAlgebra.Basis.Basic

/-! # Rigidifying a section by markings -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

variable {k S J : Type*} [Field k] [CommRing S] [Algebra k S]

/-- The markings at which the section equals zero or one already separate
the given space of sections. -/
def Determined (m : J → S →ₐ[k] k) (V : Submodule k S) (x : S) : Prop :=
  ∀ y ∈ V, (∀ j, m j x = 0 ∨ m j x = 1 → m j y = 0) → y = 0

/-- Choose a pivot with constant values at enough markings. First maximize
its zero set among valid pivots. One more nonzero evaluation then suffices. -/
theorem exists_determined [Finite J] (m : J → S →ₐ[k] k) (V : Submodule k S)
    (hsep : ∀ y ∈ V, (∀ j, m j y = 0) → y = 0)
    {M : Type*} [AddCommGroup M] [Module k M] (f : S →ₗ[k] M)
    (hf : ∃ x ∈ V, f x ≠ 0) : ∃ x ∈ V, f x ≠ 0 ∧ Determined m V x := by
  classical
  let zeros (x : S) : Set J := {j | m j x = 0}
  let good := {x | x ∈ V ∧ f x ≠ 0}
  obtain ⟨x, ⟨hx, hfx⟩, hm⟩ := Set.Finite.exists_maximalFor' zeros good
    (Set.toFinite _) (show good.Nonempty from hf)
  have hn : ∃ j, m j x ≠ 0 := by
    by_contra! h
    exact hfx ((congrArg f (hsep x hx h)).trans f.map_zero)
  obtain ⟨i, hi⟩ := hn
  refine ⟨(m i x)⁻¹ • x, V.smul_mem _ hx, ?_, ?_⟩
  · rw [map_smul]
    intro hz
    apply hfx
    simpa [smul_smul, hi] using congrArg (fun z ↦ m i x • z) hz
  intro y hy h
  have hsub : zeros x ≤ zeros y := fun j hj ↦ h j (.inl (by rw [map_smul, show m j x = 0 from hj,
    smul_zero]))
  have hyi : m i y = 0 := h i (.inr (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hi]))
  have hfy : f y = 0 := by
    by_contra h'
    exact hi (hm ⟨hy, h'⟩ hsub hyi)
  refine hsep y hy fun j ↦ ?_
  by_contra hne
  let a := m j x / m j y
  have hz : x - a • y ∈ good := ⟨V.sub_mem hx (V.smul_mem _ hy), by simpa [hfy] using hfx⟩
  have hle : zeros x ≤ zeros (x - a • y) := by
    intro l hl
    change m l (x - a • y) = 0
    rw [map_sub, map_smul, show m l x = 0 from hl, show m l y = 0 from hsub hl,
      smul_zero, sub_zero]
  have he : j ∈ zeros (x - a • y) := by
    change m j (x - a • y) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, sub_self]
  exact hne (hsub (hm hz hle he))

end Algebra.CurveCovers
