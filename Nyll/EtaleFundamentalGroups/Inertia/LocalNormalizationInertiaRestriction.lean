/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.OriginalNormalizationInertiaBaseLocalization
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # Restriction of normalization inertia along an arbitrary local map -/

public section

universe u v w

open IsLocalRing

namespace EtaleFundamentalGroups.Inertia

variable (A : Type u) (B : Type v) (Ω : Type w)
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Field Ω]
    [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Algebra A Ω] [Algebra B Ω] [IsScalarTower A B Ω]

/-- A maximal ideal of the normalization over the larger local ring
contracts to a maximal ideal over the original local ring. -/
theorem isMaximal_comap_normalization_of_local
    (Q : Ideal (integralClosure B Ω)) [Q.IsMaximal] :
    (Q.comap (normalizationBaseLocalizationRingMap A B Ω)).IsMaximal := by
  let m := normalizationBaseLocalizationRingMap A B Ω
  have hQ : (Q.under B).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap B (integralClosure B Ω)) Algebra.IsIntegral.isIntegral Q
  have h : (Q.comap m).under A = (Q.under B).comap (algebraMap A B) := by
    have hm (a : A) : m (algebraMap A (integralClosure A Ω) a) =
        algebraMap B (integralClosure B Ω) (algebraMap A B a) :=
      Subtype.ext (IsScalarTower.algebraMap_apply A B Ω a)
    ext a
    change m (algebraMap A (integralClosure A Ω) a) ∈ Q ↔
      algebraMap B (integralClosure B Ω) (algebraMap A B a) ∈ Q
    rw [hm]
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A)
  rw [h, eq_maximalIdeal hQ, maximalIdeal_comap]
  infer_instance

attribute [local instance] normalizationInertiaImageAction

variable (F L : Type w) [Field F] [Field L]
    [Algebra A F] [IsFractionRing A F] [Algebra B L] [IsFractionRing B L]
    [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    [IsScalarTower A F Ω] [IsScalarTower B L Ω]
    [Algebra.IsAlgebraic F Ω] [Algebra.IsAlgebraic L Ω]

omit [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)] in
/-- The inertia at a normalization prime maps into inertia at its
contraction. This direction needs no integrality of the base map. -/
theorem normalization_inertia_map_le_comap
    (Q : Ideal (integralClosure B Ω)) :
    (Q.inertia Gal(Ω/L)).map (AlgEquiv.restrictScalarsHom F) ≤
      (Q.comap (normalizationBaseLocalizationRingMap A B Ω)).inertia Gal(Ω/F) := by
  let m := normalizationBaseLocalizationRingMap A B Ω
  rintro _ ⟨σ, hσ, rfl⟩ b
  have hm : m ((σ.restrictScalars F) • b) = σ • m b := by
    apply Subtype.ext
    change algebraMap (integralClosure A Ω) Ω (galRestrict A F Ω _ (σ.restrictScalars F) b) =
      algebraMap (integralClosure B Ω) Ω (galRestrict B L Ω _ σ (m b))
    rw [algebraMap_galRestrict_apply A, algebraMap_galRestrict_apply B]
    rfl
  change m ((σ.restrictScalars F) • b - b) ∈ Q
  rw [map_sub, hm]
  exact hσ (m b)

end EtaleFundamentalGroups.Inertia
