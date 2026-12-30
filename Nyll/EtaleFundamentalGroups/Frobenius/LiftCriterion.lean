/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.AbelianSplitting
public import Nyll.EtaleFundamentalGroups.Frobenius.Elements
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianTrivialization

/-! # Splitting criterion at an arbitrary geometric base point -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X] {E Ω : Type u} [Field E] [Finite E]
    [Field Ω] [IsSepClosed Ω] {z : Spec (.of Ω) ⟶ X} {a : Spec (.of E) ⟶ X}
    {g : π₁ᵉᵗ(z)}

/-- The normal stabilizer of a connected Galois cover contains Frobenius
precisely when the given field point lifts without extending its field. -/
theorem IsFieldFrobenius.mem_stabilizer_iff_lift (hg : IsFieldFrobenius z a g)
    (W : FiniteEtale X) [IsGalois W] (w : (fiber z).obj W) :
    g ∈ galoisPointStabilizer W z w ↔ ∃ b : Spec (.of E) ⟶ W.left, b ≫ W.hom = a := by
  let := Fintype.ofFinite E
  obtain ⟨K, _, _, _, _, s, rfl⟩ := hg
  refine Iff.trans ?_ (fieldFrobenius_fixed_iff_lift a W K ((s.app W).inv w))
  change _ ↔ _ ∈ MulAction.stabilizer π₁ᵉᵗ(_) ((s.app W).inv w)
  rw [stabilizer_of_fiberIso_inv W _ _ s w]
  rfl

end AlgebraicGeometry.FiniteEtale
