/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Effective
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CharacterDescent
public import Nyll.EtaleFundamentalGroups.Frobenius.AbelianSplitting

/-! # Trivialization on a connected cover and extension of characters -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)} [Smooth p]
    [QuasiCompact p] [IsSeparated p] (z : Spec (.of Ω) ⟶ X)
    (W : FiniteEtale X) [ConnectedSpace W.left]

/-- A single finite Galois refinement works simultaneously for all
points that split in it, over every field of definition. -/
theorem exists_normal_subgroup_lifting :
    ∃ N : OpenNormalSubgroup π₁ᵉᵗ(z),
      ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X) {g : π₁ᵉᵗ(z)},
        IsFieldFrobenius z x g → g ∈ N → ∃ y : Spec (.of F) ⟶ W.left, y ≫ W.hom = x := by
  have : IsConnected W := isConnected_of_connectedSpace_left W
  obtain ⟨V, j, hv⟩ := exists_hom_from_galois_of_fiber_nonempty (fiber z) W
    (nonempty_fiber_of_isConnected (fiber z) W)
  let a : (fiber z).obj V := Classical.arbitrary _
  let N : OpenNormalSubgroup π₁ᵉᵗ(z) :=
    { toOpenSubgroup := ⟨MulAction.stabilizer π₁ᵉᵗ(z) a, stabilizer_isOpen _ a⟩
      isNormal' := stabilizer_normal_of_isGalois (fiber z) V a }
  refine ⟨N, ?_⟩
  intro F _ _ x g hg hn
  let := Fintype.ofFinite F
  obtain ⟨s, rfl⟩ := hg.exists_path (SeparableClosure F)
  have he := fieldFrobenius_fixed_iff_lift x V (SeparableClosure F) ((s.app V).inv a)
  have h : ∃ y : Spec (.of F) ⟶ V.left, y ≫ V.hom = x := by
    apply he.mp
    change _ ∈ MulAction.stabilizer π₁ᵉᵗ(_) ((s.app V).inv a)
    rw [stabilizer_of_fiberIso_inv V _ _ s a]
    exact hn
  obtain ⟨y, hy⟩ := h
  exact ⟨y ≫ j.left, by rw [Category.assoc, MorphismProperty.Over.w j, hy]⟩

namespace CoveringDatum

variable (hd : 0 < topologicalKrullDim X)

include hd in
/-- A cover need only trivialize the point datum over a nonempty open.
The resulting normal subgroup trivializes it on every test curve. -/
theorem trivialized_of_lifts (D : CoveringDatum p)
    (U : X.Opens) (hu : (U : Set X).Nonempty)
    (h : ∀ {F : Type u} [Field F] [Finite F] (y : Spec (.of F) ⟶ W.left),
      Set.range (show Spec (.of F) ⟶ X from y ≫ W.hom) ⊆ U → splitsAt (D.point (y ≫ W.hom))) :
    ∃ N : OpenNormalSubgroup π₁ᵉᵗ(z), D.TrivializedBy N := by
  obtain ⟨N, hn⟩ := exists_normal_subgroup_lifting z W
  refine ⟨N, D.trivializedBy_of_open_splitting N hd U hu ?_⟩
  intro F _ _ x g hx hg ha
  obtain ⟨y, rfl⟩ := hn x hg ha
  exact h y hx

include hd in
/-- All curve quotients of a trivialized character datum are effective. -/
theorem Characters.effectiveQuotients_of_trivialized {T : Type v}
    [CommGroup T] [TopologicalSpace T] [DiscreteTopology T] (χ : Characters p T)
    {N : OpenNormalSubgroup π₁ᵉᵗ(z)} (h : χ.datum.TrivializedBy N) :
    χ.EffectiveQuotients z := by
  intro η he
  have ht : η.datum.TrivializedBy N := by
    intro Y _ i _ _ L _ _ w s
    exact (h i w s).trans (he i w)
  obtain ⟨M, _, hm⟩ := ht.exists_realization hd
  exact ⟨M, hm⟩

end CoveringDatum

end AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
    [QuasiCompact p] [IsSeparated p] (z : Spec (.of Ω) ⟶ X)
    (W : FiniteEtale X) [ConnectedSpace W.left]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ)

include ht hφ in
/-- A character trivial on the points of a connected cover extends
across reciprocity. In particular this applies to the quotient by norms. -/
theorem existsUnique_character_of_lifts (hd : 0 < topologicalKrullDim X)
    (h : ∀ {F : Type u} [Field F] [Finite F] (y : Spec (.of F) ⟶ W.left),
      φ (fieldClass p (y ≫ W.hom)) = 0) :
    ∃! ψ : Additive (TopologicalAbelianization π₁ᵉᵗ(z)) →+ T,
      Continuous ψ ∧ ψ.comp (reciprocity p z) = φ := by
  let χ := characterData p ht φ hφ
  obtain ⟨N, hn⟩ := CoveringDatum.trivialized_of_lifts z W hd χ.datum ⊤ Set.univ_nonempty
    (by
      intro F _ _ y _
      let := Fintype.ofFinite F
      change χ.point (y ≫ W.hom) (FiniteField.frobeniusAlgEquivOfAlgebraic F
        (SeparableClosure F)) = 1
      exact (characterData_point p ht φ hφ (y ≫ W.hom)).trans
        (congrArg Multiplicative.ofAdd (h y)))
  exact existsUnique_character_of_effective p z ht φ hφ hd
    (χ.effectiveQuotients_of_trivialized z hd hn)

end HigherDimensionalClassFieldTheory.Wiesend
