/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.TrivialAction
import Nyll.SchemeTheory.RingTheory.Etale.KummerFrobenius

/-! # Congruences on residue cardinalities cut out by Frobenius -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {R : Type u} [CommRing R] [IsDomain R] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Spec (.of R))

/-- On an affine scheme on which n is a unit, the congruence that
the field size is not one modulo n is detected by an open subset of
the fundamental group, via its action on the n-th roots of unity. -/
theorem exists_open_cyclotomic (n : ℕ) (hn : IsUnit (n : R)) :
    ∃ V : Set π₁ᵉᵗ(z), IsOpen V ∧
      ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ Spec (.of R)) (g : π₁ᵉᵗ(z)),
        IsFieldFrobenius z x g → (g ∈ V ↔ ¬ n ∣ Nat.card F - 1) := by
  let P := Polynomial.X ^ n - Polynomial.C (1 : R)
  let B := AdjoinRoot P
  obtain ⟨_, _⟩ := AdjoinRoot.etale_and_finite_X_pow_sub_C_of_isUnit n 1 hn isUnit_one
  let p := Spec.algebraMap R B
  have : IsFinite p := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Etale p := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  have : IsFiniteEtale p := ⟨⟩
  let W := FiniteEtale.mk p
  let U (w : (fiber z).obj W) := {g : π₁ᵉᵗ(z) | g • w = w}
  have hc (w) : IsClosed (U w) :=
    (MulAction.stabilizer π₁ᵉᵗ(z) w).isClosed_of_isOpen (stabilizer_isOpen _ w)
  refine ⟨(⋂ w, U w)ᶜ, (isClosed_iInter hc).isOpen_compl, ?_⟩
  intro F _ _ x g h
  let := Fintype.ofFinite F
  obtain ⟨L, _, _, _, _, he⟩ := h.exists_all_fixed_iff p
  obtain ⟨φ, hφ⟩ := Spec.map_surjective x
  rw [Set.mem_compl_iff, Set.mem_iInter]
  apply not_congr
  refine he.trans (Iff.trans ?_ (AdjoinRoot.frobenius_fixed_iff_dvd φ.hom L n hn))
  have hf (ψ : CommRingCat.of B ⟶ CommRingCat.of L) :
      Spec.map ψ ≫ p = ξ F L ≫ x ↔
        ψ.hom.comp (AdjoinRoot.of P) = (algebraMap F L).comp φ.hom := by
    change Spec.map ψ ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.of P)) =
      Spec.map (CommRingCat.ofHom (algebraMap F L)) ≫ x ↔ _
    rw [← hφ, ← Spec.map_comp, ← Spec.map_comp]
    exact ⟨fun h ↦ congrArg CommRingCat.Hom.hom (Spec.map_injective h),
      fun h ↦ congrArg Spec.map (CommRingCat.hom_ext h)⟩
  constructor
  · intro hall ψ hψ
    have hs := hall _ ((hf (CommRingCat.ofHom ψ)).mpr hψ)
    rw [← Spec.map_comp] at hs
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hs)
  · intro hall y hy
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective y
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (hall ψ.hom ((hf ψ).mp hy)))

end AlgebraicGeometry.FiniteEtale
