/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Arithmetic.FreeCover
public import Nyll.EtaleFundamentalGroups.Frobenius.DeckCharacter

/-! # Frobenius evaluation on the free quotient -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry.SemilinearDescent

namespace AlgebraicGeometry.FiniteEtale

variable {G : Type*} [Group G] [Finite G] {S : Type u} [CommRing S] [IsDomain S]
    [Algebra.FiniteType ℤ S] [MulSemiringAction G S] (h : MulSemiringAction.HasUnitDifferences G S)

local notation "A" => FixedPoints.subring S G
local notation "q" => Spec.algebraMap A S

local notation "Fr" E:max => specAction (AlgebraicClosure E)
    (FiniteField.frobeniusAlgEquivOfAlgebraic E (AlgebraicClosure E))

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Spec (.of (FixedPoints.subring S G)))
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]

include h in
/-- All characters of the given action are read off from equivariant
lifts of field-valued points, including ramified residue characteristics. -/
theorem exists_invariant_character (e : G →* Multiplicative T) :
    ∃ ψ : Additive (TopologicalAbelianization π₁ᵉᵗ(z)) →+ T, Continuous ψ ∧
      ∀ {E : Type u} [Field E] [Fintype E] (x : Spec (.of E) ⟶ Spec (.of A))
        (a : Spec (.of (AlgebraicClosure E)) ⟶ Spec (.of S)) (g : G),
        a ≫ q = Spec.algebraMap E (AlgebraicClosure E) ≫ x →
        Fr E ≫ a = a ≫ specAction S g →
        ψ (Additive.ofMul (fieldPointFrobenius z x)) = (e g).toAdd := by
  have := invariantCover_galois h z
  let d := MulEquiv.ofBijective (invariantDeck h) (invariantDeck_bijective h z)
  obtain ⟨ψ, hc, hv⟩ := exists_character_of_deck z (invariantCover h) (e.comp d.symm.toMonoidHom)
  refine ⟨ψ, hc, ?_⟩
  intro E _ _ x a g ha hg
  have he : (e.comp d.symm.toMonoidHom) (MulOpposite.op (d g).unop) = e g :=
    congrArg e (d.symm_apply_apply g)
  exact (hv x a (d g).unop ha hg.symm).trans (congrArg Multiplicative.toAdd he)

include h in
/-- Any point possesses a geometric lift on which arithmetic Frobenius
acts by some group element. -/
theorem exists_invariant_lift {E : Type u} [Field E] [Fintype E]
    (x : Spec (.of E) ⟶ Spec (.of A)) :
    ∃ (a : Spec (.of (AlgebraicClosure E)) ⟶ Spec (.of S)) (g : G),
      a ≫ q = Spec.algebraMap E (AlgebraicClosure E) ≫ x ∧ Fr E ≫ a = a ≫ specAction S g := by
  let K := AlgebraicClosure E
  let y := Spec.algebraMap E K ≫ x
  have := invariantCover_galois h y
  let w : (fiber y).obj (invariantCover h) := Classical.arbitrary _
  let a : Spec (.of K) ⟶ Spec (.of S) := (fiberObjEquivHom y (invariantCover h) w).left
  have ha : a ≫ q = y := Over.w (fiberObjEquivHom y (invariantCover h) w)
  have ht : Fr E ≫ Spec.algebraMap E K = Spec.algebraMap E K := by
    unfold specAction
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun r ↦
      (FiniteField.frobeniusAlgEquivOfAlgebraic E K).commutes r)
  obtain ⟨g, hg⟩ := invariantCover_translate h a (Fr E ≫ a) (by
    rw [Category.assoc, ha]
    unfold y
    rw [← Category.assoc, ht])
  exact ⟨a, g, ha, hg.symm⟩

end AlgebraicGeometry.FiniteEtale
