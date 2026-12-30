/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Arithmetic.FreeCharacter
public import Nyll.SchemeTheory.Descent.FreeProjection

/-! # Prescribing a character on a mixed-characteristic twist -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory FiniteField

namespace AlgebraicGeometry.SemilinearDescent

open AlgebraicGeometry.FiniteEtale

namespace FreeTwist

variable {E L : Type u} [Field E] [Fintype E] [Field L] [Finite L] [Algebra E L]
    {X Y : Scheme.{u}} {s : Y ⟶ Y} {x : Spec (.of E) ⟶ Y} (D : FreeTwist L s x)

local notation "F" => frobeniusAlgEquivOfAlgebraic E L
local notation "A" => FixedPoints.subring D.S Gal(L/E)
local notation "q" => Spec.algebraMap A D.S

variable [Algebra.FiniteType ℤ D.S]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]

/-- The given value at the fixed point is transported to all finite
points using the powers of the original automorphism on their lifts. -/
theorem exists_character {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Spec (.of A))
    (j : Y ⟶ X) (i : Spec (.of A) ⟶ X) (hi : q ≫ i = D.a ≫ j)
    (t : T) (ht : Module.finrank E L • t = 0) :
    ∃ ψ : Additive (TopologicalAbelianization π₁ᵉᵗ(z)) →+ T, Continuous ψ ∧
      ψ (Additive.ofMul (fieldPointFrobenius z D.c)) = t ∧
      ∀ {K : Type u} [Field K] [Fintype K] (v : Spec (.of K) ⟶ Spec (.of A)),
        ∃ (n : ℕ) (a : Spec (.of (AlgebraicClosure K)) ⟶ Y),
          a ≫ j = Spec.algebraMap K (AlgebraicClosure K) ≫ v ≫ i ∧
          Spec.map (CommRingCat.ofHom (frobeniusAlgEquivOfAlgebraic K
            (AlgebraicClosure K)).toRingHom) ≫ a = a ≫ (End.of s ^ n).asHom ∧
          ψ (Additive.ofMul (fieldPointFrobenius z v)) = n • t := by
  obtain ⟨e, he⟩ := exists_frobenius_action E L (Multiplicative.ofAdd t)
    (by rw [← ofAdd_nsmul, ht, ofAdd_zero])
  obtain ⟨ψ, hc, hv⟩ := exists_invariant_character D.free z e
  obtain ⟨b, hb, hf⟩ := D.exists_frobenius_lift
  refine ⟨ψ, hc, ?_, ?_⟩
  · rw [hv D.c b F hb hf, he]
    rfl
  · intro K _ _ v
    obtain ⟨a, g, ha, hg⟩ := exists_invariant_lift D.free v
    obtain ⟨n, rfl⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow E L).surjective g
    refine ⟨n.val, a ≫ D.a, ?_, ?_, ?_⟩
    · rw [Category.assoc, ← hi, ← Category.assoc, ha, Category.assoc]
    · change specAction (AlgebraicClosure K)
        (frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)) ≫ a ≫ D.a = _
      rw [← Category.assoc, hg, Category.assoc, D.act_pow, Category.assoc]
    · rw [hv _ a _ ha hg, map_pow, he, toAdd_pow]
      rfl

end FreeTwist

end AlgebraicGeometry.SemilinearDescent
