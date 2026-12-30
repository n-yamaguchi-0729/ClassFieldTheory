/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.Elements

/-! # Closure comparison and powers of Frobenius -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {z : Spec (.of Ω) ⟶ X} {E : Type u} [Field E] [Finite E] {x : Spec (.of E) ⟶ X}
    {g : π₁ᵉᵗ(z)} (h : IsFieldFrobenius z x g)

namespace IsFieldFrobenius

include h

/-- Every representative can be computed using any specified separable closure. -/
theorem exists_path (K : Type u) [Field K] [Algebra E K] [IsSepClosure E K] [IsSepClosed K] :
    let := Fintype.ofFinite E
    ∃ t : fiber (ξ E K ≫ x) ≅ fiber z, repointedFieldPointGaloisHom E K x z t
      (FiniteField.frobeniusAlgEquivOfAlgebraic E K) = g := by
  intro fin
  obtain ⟨L, _, _, _, _, s, rfl⟩ := h
  let e := IsSepClosure.equiv E K L
  let w := fieldSourceClosureFiberIso x e
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E K
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic E L
  have he : AlgEquiv.autCongr e σ = τ := by
    apply AlgEquiv.ext
    intro a
    change e (e.symm a ^ Fintype.card E) = a ^ Fintype.card E
    rw [map_pow, e.apply_symm_apply]
  refine ⟨w ≪≫ s, ?_⟩
  change (w ≪≫ s).conjAut (fieldSourceAbsoluteGaloisHom E K x σ) =
    s.conjAut (fieldSourceAbsoluteGaloisHom E L x τ)
  rw [Iso.trans_conjAut, ← he]
  exact congrArg s.conjAut (fieldSourceClosureGroupEquiv_galois x e σ)

/-- Two elements over the same field-valued point are conjugate. -/
theorem conjugate {g' : π₁ᵉᵗ(z)} (h' : IsFieldFrobenius z x g') :
    ∃ a : π₁ᵉᵗ(z), g' = a * g * a⁻¹ := by
  let K := SeparableClosure E
  obtain ⟨s, hs⟩ := h.exists_path K
  obtain ⟨t, ht⟩ := h'.exists_path K
  let := Fintype.ofFinite E
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E K
  refine ⟨Aut.of (s.symm ≪≫ t), ?_⟩
  rw [← ht, ← hs]
  exact continuousConjAut_eq_conj s t (fieldSourceAbsoluteGaloisHom E K x σ)

/-- Under extension of the field of definition one can retain the
particular representative and take its degree power. -/
theorem extension (F : Type u) [Field F] [Finite F] [Algebra E F] :
    IsFieldFrobenius z (ξ E F ≫ x) (g ^ Module.finrank E F) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  let K := SeparableClosure F
  let : Algebra E K := ((algebraMap F K).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F K := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.trans E F K
  have : IsSepClosure E K := ⟨inferInstance, inferInstance⟩
  let w := ξ E F ≫ x
  have hw : ξ F K ≫ w = ξ E K ≫ x :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) (fieldGeometricPoint_comp E F K))
  let s := eqToIso (congrArg fiber hw)
  obtain ⟨t, ht⟩ := h.exists_path K
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic E K
  have hs : s.conjAut (fieldSourceAbsoluteGaloisHom F K w σ) =
      fieldSourceAbsoluteGaloisHom E K x (τ ^ Module.finrank E F) := by
    rw [← FiniteField.frobeniusAlgEquiv_restrictScalars E F K]
    exact fieldSourceAbsoluteGaloisHom_eqToIso E F K w x hw σ
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, s ≪≫ t, ?_⟩
  rw [← ht]
  change (s ≪≫ t).conjAut (fieldSourceAbsoluteGaloisHom F K w σ) =
    t.conjAut (fieldSourceAbsoluteGaloisHom E K x τ) ^ _
  rw [Iso.trans_conjAut, hs, map_pow, map_pow]

end IsFieldFrobenius

end AlgebraicGeometry.FiniteEtale
