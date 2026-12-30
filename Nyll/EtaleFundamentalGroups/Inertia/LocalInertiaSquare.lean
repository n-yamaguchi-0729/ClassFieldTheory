/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.LocalNormalizationInertiaRestriction

/-! # Inertia along a commutative square of local rings and field sources -/

public section

universe u

open IsLocalRing

namespace EtaleFundamentalGroups.Inertia

attribute [local instance] normalizationInertiaImageAction

variable {A B F L Ω Λ : Type u}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Field F] [Field L] [Field Ω] [Field Λ]
    [Algebra A F] [IsFractionRing A F] [Algebra B L] [IsFractionRing B L]
    [Algebra F Ω] [Algebra L Λ] [Algebra A Ω] [Algebra B Λ]
    [IsScalarTower A F Ω] [IsScalarTower B L Λ]
    [Algebra.IsAlgebraic F Ω] [Algebra.IsAlgebraic L Λ]

/-- An inertia element restricts to an inertia element at the contracted prime.
The two ambient fields may differ. In particular no separability hypothesis
on the function field extension induced by the local map is needed. -/
theorem inertia_of_normalization_square (φ : A →+* B) [IsLocalHom φ]
    (e : Ω →+* Λ) (he : (algebraMap B Λ).comp φ = e.comp (algebraMap A Ω))
    (σ : Gal(Λ/L)) (τ : Gal(Ω/F)) (h : ∀ a, e (τ a) = σ (e a))
    (Q : Ideal (integralClosure B Λ)) [Q.IsMaximal] (hQ : σ ∈ Q.inertia Gal(Λ/L)) :
    ∃ P : Ideal (integralClosure A Ω), P.IsMaximal ∧ τ ∈ P.inertia Gal(Ω/F) := by
  let m : integralClosure A Ω →+* integralClosure B Λ :=
    { toFun := fun a ↦ ⟨e a.val, IsIntegral.map_of_comp_eq φ e he a.property⟩
      map_zero' := Subtype.ext (map_zero e)
      map_one' := Subtype.ext (map_one e)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _) }
  refine ⟨Q.comap m, ?_, ?_⟩
  · have hq : (Q.under B).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
        (algebraMap B (integralClosure B Λ)) Algebra.IsIntegral.isIntegral Q
    have hp : (Q.comap m).under A = (Q.under B).comap φ := by
      have hm (a : A) : m (algebraMap A (integralClosure A Ω) a) =
          algebraMap B (integralClosure B Λ) (φ a) := Subtype.ext (RingHom.congr_fun he.symm a)
      ext a
      change m (algebraMap A (integralClosure A Ω) a) ∈ Q ↔
        algebraMap B (integralClosure B Λ) (φ a) ∈ Q
      rw [hm]
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A)
    rw [hp, eq_maximalIdeal hq, maximalIdeal_comap]
    infer_instance
  intro a
  have hm : m (τ • a) = σ • m a := by
    apply Subtype.ext
    change e (algebraMap (integralClosure A Ω) Ω (galRestrict A F Ω _ τ a)) =
      algebraMap (integralClosure B Λ) Λ (galRestrict B L Λ _ σ (m a))
    rw [algebraMap_galRestrict_apply A, algebraMap_galRestrict_apply B]
    exact h _
  change m (τ • a - a) ∈ Q
  rw [map_sub, hm]
  exact hQ (m a)

end EtaleFundamentalGroups.Inertia
