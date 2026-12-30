/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Image

/-! # Degree and the arithmetic projection -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X)

local notation "κ" => AlgebraicClosure k
local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => AddMonoidHom.toMultiplicativeLeft (reciprocity p z)
local notation "d" => AddMonoidHom.toMultiplicative (ChowZero.degree p)

/-- Density already implies the existence of every integral degree when the
structural map is onto and the degree-zero part is finite. -/
theorem degree_surjective [Finite (ChowZero.degree p).ker] [GeometricallyConnected p]
    (hd : DenseRange ρ) : Function.Surjective (ChowZero.degree p) := by
  intro n
  obtain ⟨g, hg⟩ :=
    abelianArithmetic_surjective k κ p z (frobeniusPowers k (Multiplicative.ofAdd n))
  obtain ⟨a, ha, _⟩ := (exists_reciprocity_iff p z hd g n).mpr hg
  exact ⟨a, ha⟩

omit [IsIntegral X] [IsProper p] in
/-- Integral Frobenius powers are dense in the absolute Galois group. -/
theorem frobeniusPowers_denseRange : DenseRange (frobeniusPowers k) := by
  let := Fintype.ofFinite k
  let e := residueAbsoluteFrobeniusEquivIn k κ
  have hd : DenseRange (Multiplicative.ofAdd : ZHat → Multiplicative ZHat) :=
    Multiplicative.ofAdd.surjective.denseRange
  have hi := hd.comp denseRange_intCast_zHat continuous_id
  refine Dense.mono ?_ (e.surjective.denseRange.comp hi e.continuous)
  rintro _ ⟨n, rfl⟩
  refine ⟨Multiplicative.ofAdd n, e.symm.injective ?_⟩
  rw [Function.comp_apply, e.symm_apply_apply]
  exact Multiplicative.ext (frobeniusPowers_degree (k := k) n)

/-- If the arithmetic projection is injective, surjectivity of the
integer degree suffices for density. -/
theorem reciprocity_denseRange_of_arithmetic_injective
    (ha : Function.Injective (abelianArithmetic k κ p z))
    (hs : Function.Surjective (ChowZero.degree p)) : DenseRange ρ := by
  let f := abelianArithmetic k κ p z
  have ht := f.continuous.isClosedEmbedding ha
  have hr : Dense (Set.range (f ∘ ρ)) := by
    refine Dense.mono ?_ (frobeniusPowers_denseRange (k := k))
    rintro _ ⟨n, rfl⟩
    obtain ⟨a, ha⟩ := hs n.toAdd
    refine ⟨Multiplicative.ofAdd a, ?_⟩
    exact (profiniteDegree_eq_intCast p z _ _).mp
      ((profiniteDegree_reciprocity p z a).trans (congrArg Int.cast ha))
  intro g
  rw [ht.isInducing.closure_eq_preimage_closure_image, ← Set.range_comp]
  exact hr (f g)

end HigherDimensionalClassFieldTheory
