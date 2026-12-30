/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceIncidentVanishing
public import Nyll.SchemeTheory.Nisnevich.PunctureModulus

/-! # Reading the incident conditions in the local fraction field -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData) (x : X)

local notation "F" => X.functionField
local notation "R" => X.presheaf.stalk x
local notation "E" => FractionRing (R)

/-- A nonzero element of the fraction field of the stalk viewed on the scheme. -/
abbrev ofRationalUnitAt :=
  Units.map (functionFieldEquivFractionRing x).symm.toRingEquiv.toRingHom.toMonoidHom

theorem rationalUnitAt_ofRationalUnitAt (u : (E)ˣ) :
    rationalUnitAt x (ofRationalUnitAt x u) = u :=
  Units.ext ((functionFieldEquivFractionRing x).apply_symm_apply _)

theorem ofRationalUnitAt_principal (p : HeightOnePrime (R)) (J : Ideal (At p)) {u : (E)ˣ}
    (hu : u ∈ DVR.principal (E) J) :
    ofRationalUnitAt x u ∈ DVR.principal (F)
      (J.map (Puncture.stalkPrimeEquiv x p).symm.toRingHom) := by
  obtain ⟨t, ht, e⟩ := (DVR.mem_principal _ _ _).mp hu
  let f := (Puncture.stalkPrimeEquiv x p).symm.toRingHom
  refine (DVR.mem_principal _ _ _).mpr ⟨Units.map f.toMonoidHom t, ?_, ?_⟩
  · have h := Ideal.mem_map_of_mem f ht
    rw [map_sub, map_one] at h
    exact h
  · change _ = (functionFieldEquivFractionRing x).symm (u : E)
    rw [← e, Puncture.stalkFieldEquiv_symm_commutes]
    rfl

variable [JacobsonSpace X] (hd : ∀ z : Boundary I, coheight z.val.val = 2)
    (hi : genericPoint X ∉ I.support)

local notation "J" => I.stalkIdeal x

include hd hi in
theorem incidentPrincipal_of_fraction {u : (E)ˣ}
    (hu : ∀ p : boundaryPrimes (J),
      u ∈ DVR.principal (E) ((J).map (algebraMap (R) (At p.val)))) :
    IncidentPrincipal I x (ofRationalUnitAt x u) := by
  intro η hη he
  obtain ⟨p, rfl⟩ := exists_pointOfHeightOnePrime_eq he (coheight_boundary_generic I hd hi hη)
  have h := ofRationalUnitAt_principal x p _ (hu ⟨p, (Puncture.mem_support_iff I x p).mp hη.1⟩)
  rwa [Puncture.map_stalkIdeal_symm] at h

include hd hi in
theorem incidentRegular_of_fraction {v : (E)ˣ}
    (hv : ∀ p : boundaryPrimes (J), v ∈ DVR.principal (E) (⊤ : Ideal (At p.val))) :
    IncidentRegular I x (ofRationalUnitAt x v) := by
  intro η hη he
  obtain ⟨p, rfl⟩ := exists_pointOfHeightOnePrime_eq he (coheight_boundary_generic I hd hi hη)
  have h := ofRationalUnitAt_principal x p _ (hv ⟨p, (Puncture.mem_support_iff I x p).mp hη.1⟩)
  rwa [Ideal.map_top] at h

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
