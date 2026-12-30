/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceIncidentInduction

/-! # Vanishing on symbols satisfying the local boundary conditions

Only the curves through the chosen point are tested. Along these curves
the first entry is principal and the second a unit. No condition on the
orders of either entry along interior curves is imposed.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (I : X.IdealSheafData) {A : Type v} [AddCommGroup A] (χ : SurfaceCharacters I A)
    (hχ : HasSurfaceModulus I χ) (hX : HasCommonAffine X)
    (hd : ∀ x : Boundary I, coheight x.val.val = 2)
    (hr : ∀ u v, ∑ᶠ x, surfaceCharacter I χ x (fieldPair u v) = 0)
    (hi : genericPoint X ∉ I.support) (hf : (boundaryGenerics I).Finite) (x : Boundary I)
    {m : ℕ} (hm : 0 < m) (ht : ∀ z : A, m • z = 0)

local notation "F" => X.functionField
local notation "R" => X.presheaf.stalk x.val.val

include hχ hX hd hr hi hf hm ht in
theorem surfaceCharacter_incident_prime {u b : X.functionFieldˣ}
    (hu : GenericallyPrincipal I u) (hb : IncidentRegular I x.val.val b)
    {b₀ : R} (hp : Prime b₀) (eb : (b : F) = algebraMap (R) (F) b₀) :
    surfaceCharacter I χ x (fieldPair u b) = 0 := by
  obtain ⟨l, hl, hb'⟩ := exists_genericallyRegular I hd hi hX hf x hb
  obtain ⟨t, _, e⟩ := (DVR.mem_principal _ _ _).mp hl
  have hp' : Prime (b₀ * t) := (prime_mul_units t).mpr hp
  have e' : (↑(b * l) : F) = algebraMap (R) (F) (b₀ * t) := by
    rw [Units.val_mul, eb, map_mul, e]
  have h := surfaceCharacter_prime_of_exponent I χ hχ hX hd hr hf x hm ht hu hb' hp' e'
  rwa [fieldPair_mul_right, map_add, fieldPair_swap u l, map_neg,
    surfaceCharacter_principal I χ hχ x hl, neg_zero, add_zero] at h

variable [UniqueFactorizationMonoid (X.presheaf.stalk x.val.val)]

include hχ hX hd hr hi hf hm ht in
theorem surfaceCharacter_incident_regular {u v : X.functionFieldˣ}
    (hu : GenericallyPrincipal I u) (hv : IncidentRegular I x.val.val v) :
    surfaceCharacter I χ x (fieldPair u v) = 0 := by
  refine incidentRegular_induction I x.val.val
    (fun v => surfaceCharacter I χ x (fieldPair u v) = 0)
    (fun _ h => surfaceCharacter_regularUnits I χ hχ hX hd hr x hu h)
    (fun _ hp _ e h => surfaceCharacter_incident_prime I χ hχ hX hd hr hi hf x hm ht hu h hp e)
    ?_ ?_ hf hv
  · intro a b ha hb
    rw [fieldPair_mul_right, map_add, ha, hb, add_zero]
  · intro a b ha hb
    rw [fieldPair_div_right, map_sub, ha, hb, sub_zero]

include hχ hX hd hr hi hf hm ht in
theorem surfaceCharacter_incident {u v : X.functionFieldˣ}
    (hu : IncidentPrincipal I x.val.val u) (hv : IncidentRegular I x.val.val v) :
    surfaceCharacter I χ x (fieldPair u v) = 0 := by
  obtain ⟨l, hl, hu'⟩ := exists_genericallyPrincipal I hd hi hX hf x hu
  have h := surfaceCharacter_incident_regular I χ hχ hX hd hr hi hf x hm ht hu' hv
  rwa [fieldPair_mul_left, map_add, surfaceCharacter_principal I χ hχ x hl, add_zero] at h

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
