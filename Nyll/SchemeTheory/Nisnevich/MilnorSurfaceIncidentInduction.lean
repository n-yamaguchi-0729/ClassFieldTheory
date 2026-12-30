/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceIncidentRatio

/-! # Factoring rational units along incident curves

At a factorial local ring, any rational function invertible along
the incident boundary curves is a product of local units and integral
powers of prime germs avoiding those curves. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

variable {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData) (x : X)

local notation "F" => X.functionField
local notation "R" => X.presheaf.stalk x
local notation "ι" => algebraMap (R) (F)

variable [UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (P : X.functionFieldˣ → Prop)
    (hunit : ∀ v ∈ regularUnits x, P v)
    (hprime : ∀ a : X.presheaf.stalk x, Prime a → ∀ v : X.functionFieldˣ,
      (v : X.functionField) = algebraMap _ _ a → IncidentRegular I x v → P v)
    (hmul : ∀ u v, P u → P v → P (u * v))

include hunit hprime hmul in
theorem incidentRegular_induction_germ (a : R) :
    ∀ v : X.functionFieldˣ, (v : F) = ι a → IncidentRegular I x v → P v := by
  refine UniqueFactorizationMonoid.induction_on_prime a ?_ ?_ ?_
  · intro v ev _
    exact (v.ne_zero (ev.trans (map_zero _))).elim
  · intro t ht v e _
    exact hunit v ((regularUnits_of_germ x e).mpr ht)
  · intro t p ht hp ih v e h
    let r := Puncture.genericUnit x ht
    let q := Puncture.genericUnit x hp.ne_zero
    have er : (r : F) = ι t := rfl
    have eq : (q : F) = ι p := rfl
    have hr := IncidentRegular.of_dvd I x h e er (dvd_mul_left _ _)
    have hq := IncidentRegular.of_dvd I x h e eq (dvd_mul_right _ _)
    rw [show v = q * r from Units.ext (e.trans (map_mul _ _ _))]
    exact hmul q r (hprime p hp q eq hq) (ih r er hr)

include hunit hprime hmul in
theorem incidentRegular_induction (hdiv : ∀ u v, P u → P v → P (u / v))
    (hf : (boundaryGenerics I).Finite) {v : X.functionFieldˣ} (hv : IncidentRegular I x v) :
    P v := by
  obtain ⟨a, b, u, w, ea, eb, rfl, hu, hw⟩ := exists_incident_ratio I x hf hv
  exact hdiv u w (incidentRegular_induction_germ I x P hunit hprime hmul a u ea hu)
    (incidentRegular_induction_germ I x P hunit hprime hmul b w eb hw)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
