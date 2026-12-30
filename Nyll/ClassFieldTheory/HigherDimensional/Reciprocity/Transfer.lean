/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.ClassFieldTheory
public import Nyll.SchemeTheory.Cycles.Zero.DegreeZero

/-! # Transport of unramified class field theory by proper morphisms -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {p : X ⟶ Spec (.of k)} [IsProper p] {z : Spec (.of Ω) ⟶ X}
    {q : Y ⟶ Spec (.of k)} [IsProper q] {y : Spec (.of L) ⟶ Y}
    (f : X ⟶ Y) [IsProper f] (h : f ≫ q = p)

local notation "π" => abelianFundamentalGroupHom z f y

include h

/-- A proper morphism surjective on abelianized fundamental groups
transports density to the target. -/
theorem denseRange_of_surjective_fundamentalGroup
    (hs : Function.Surjective π) (hd : DenseRange (reciprocity p z).toMultiplicativeLeft) :
    DenseRange (reciprocity q y).toMultiplicativeLeft := by
  refine Dense.mono ?_ (hs.denseRange.comp hd (π).continuous)
  rintro _ ⟨a, rfl⟩
  exact ⟨Multiplicative.ofAdd (ChowZero.push p q f h a.toAdd),
    (reciprocity_push p z q y f h a.toAdd).symm⟩

/-- A surjective pushforward and a bijective map on abelianized fundamental
groups suffice for descent. -/
theorem IsClassFieldTheory.of_push_surjective (hp : IsClassFieldTheory p z)
    (hs : Function.Surjective (ChowZero.push p q f h))
    (he : Function.Bijective π) : IsClassFieldTheory q y := by
  have := hp.finite
  refine ⟨Finite.of_surjective _ (ChowZero.pushZero_surjective p q f h hs), ?_,
    denseRange_of_surjective_fundamentalGroup f h he.2 hp.dense⟩
  intro a b hab
  obtain ⟨u, rfl⟩ := hs a
  obtain ⟨v, rfl⟩ := hs b
  have hv : π (reciprocity p z u).toMul = π (reciprocity p z v).toMul := by
    rw [reciprocity_push p z q y f h, reciprocity_push p z q y f h, hab]
  exact congrArg (ChowZero.push p q f h) (hp.injective (Additive.toMul.injective (he.1 hv)))

/-- Conversely, a bijective pushforward and injectivity on abelianized
fundamental groups suffice to pass to the source. -/
theorem IsClassFieldTheory.of_push_bijective (hq : IsClassFieldTheory q y)
    (hb : Function.Bijective (ChowZero.push p q f h))
    (hi : Function.Injective π) : IsClassFieldTheory p z := by
  have := hq.finite
  refine ⟨Finite.of_injective _ (ChowZero.pushZero_injective p q f h hb.1), ?_, ?_⟩
  · intro a b hab
    apply hb.1
    apply hq.injective
    apply Additive.toMul.injective
    rw [← reciprocity_push p z q y f h, ← reciprocity_push p z q y f h, hab]
  · have ht := (π).continuous.isClosedEmbedding hi
    have hr : Dense (Set.range (π ∘ (reciprocity p z).toMultiplicativeLeft)) := by
      refine Dense.mono ?_ hq.dense
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := hb.2 a.toAdd
      refine ⟨Multiplicative.ofAdd b, ?_⟩
      change π (reciprocity p z b).toMul = (reciprocity q y a.toAdd).toMul
      rw [reciprocity_push p z q y f h, hb]
    intro g
    rw [ht.isInducing.closure_eq_preimage_closure_image, ← Set.range_comp]
    exact hr (π g)

end HigherDimensionalClassFieldTheory
