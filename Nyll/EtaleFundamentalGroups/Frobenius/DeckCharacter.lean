/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.DeckAction
public import Nyll.EtaleFundamentalGroups.GaloisCategories.GaloisObjectQuotient
import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # Evaluating a deck character on arithmetic Frobenius -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ X) (W : FiniteEtale X) [IsGalois W]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]

/-- A character of the opposite deck group defines a continuous
abelian character with prescribed values on all Frobenius lifts. -/
theorem exists_character_of_deck (e : (Aut W)ᵐᵒᵖ →* Multiplicative T) :
    ∃ ψ : Additive (TopologicalAbelianization π₁ᵉᵗ(z)) →+ T, Continuous ψ ∧
      ∀ {E : Type u} [Field E] [Fintype E] (x : Spec (.of E) ⟶ X)
        (a : Spec (.of (AlgebraicClosure E)) ⟶ W.left) (d : Aut W),
        a ≫ W.hom = ξ E (AlgebraicClosure E) ≫ x →
        a ≫ d.asIso.hom.left = Spec.map (CommRingCat.ofHom
          (FiniteField.frobeniusAlgEquivOfAlgebraic E (AlgebraicClosure E)).toRingHom) ≫ a →
        ψ (Additive.ofMul (fieldPointFrobenius z x)) = (e (MulOpposite.op d)).toAdd := by
  let w : (fiber z).obj W := Classical.arbitrary _
  let q := galoisObjectQuotientMonoidHom (fiber z) π₁ᵉᵗ(z) W w
  have hc : Continuous (e.comp q) := by
    apply ProCGroups.MonoidHom.continuous_of_isOpen_ker_to_discrete
    refine Subgroup.isOpen_mono (show q.ker ≤ (e.comp q).ker from ?_) ?_
    · intro g hg
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]
    · unfold q
      rw [galoisObjectQuotientMonoidHom_ker]
      exact stabilizer_isOpen π₁ᵉᵗ(z) w
  let b : π₁ᵉᵗ(z) →ₜ* Multiplicative T := ⟨e.comp q, hc⟩
  let f := TopologicalAbelianization.lift b
  refine ⟨f.toMonoidHom.toAdditiveLeft, f.continuous, ?_⟩
  intro E _ _ x a d ha hd
  obtain ⟨g, hg, he⟩ := exists_fieldFrobenius_smul_eq_of_lift z x W w d a ha hd
  have hq : q g = MulOpposite.op d := by
    apply MulOpposite.unop_injective
    apply (evaluationEquivOfIsGalois (fiber z) W w).injective
    exact (galoisObjectQuotientMonoidHom_evaluation (fiber z) π₁ᵉᵗ(z) W w g).trans he
  rw [← hg.abelian]
  exact congrArg (fun v ↦ (e v).toAdd) hq

end AlgebraicGeometry.FiniteEtale
