/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupAttached

/-! # Comparison of branch valuations under a strict transform -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

variable {S : Type u} [CommRing S] [IsLocalRing S]
    {g : R →+* S} {b : Branches R} {c : Branches S}

omit [IsDomain R] [IsNoetherianRing R] in
theorem matches_iff : Matches g b c ↔
    ∃ j : S →+* ValRing b.1 b.2, IsLocalHom j ∧
      (∀ r, j (g r) = toVal b.1 b.2 r) ∧ Attached (V := ValRing b.1 b.2) j c := by
  constructor
  · rintro ⟨e, he⟩
    let := toVal_local c.1 c.2
    refine ⟨e.symm.toRingHom.comp (toVal c.1 c.2), ?_, fun r => ?_, ⟨e.symm, fun _ => rfl⟩⟩
    · refine IsLocalHom.mk fun s hs => isUnit_of_map_unit (toVal c.1 c.2) s ?_
      have ht := hs.map e.toRingHom
      change IsUnit (e (e.symm (toVal c.1 c.2 s))) at ht
      rwa [e.apply_symm_apply] at ht
    · exact (e.symm_apply_eq).mpr (he r).symm
  · rintro ⟨j, _, hj, e, he⟩
    refine ⟨e.symm, fun r => ?_⟩
    exact (e.symm_apply_eq).mpr ((he (g r)).trans (hj r)).symm

omit [IsDomain R] [IsNoetherianRing R] in
theorem Matches.hasLift [Algebra R S] (h : Matches (algebraMap R S) b c) :
    HasLift (R := R) (V := ValRing b.1 b.2) (toVal b.1 b.2) S := by
  obtain ⟨j, hj, e, _⟩ := matches_iff.mp h
  exact ⟨j, hj, e⟩

variable [IsLocalRing R] [IsDomain S] [IsNoetherianRing S]

omit [IsDomain R] in
theorem exists_unique_below (hd : ringKrullDim R = 2)
    (he : ringKrullDim S = 2) (hi : Function.Injective g)
    [IsLocalHom g] (c : Branches S) (hc : Clears g c.1.val.asIdeal) :
    ∃! b : Branches R, Matches g b c := by
  let := valDvr c.1 c.2 he
  let := toVal_local c.1 c.2
  let j : R →+* ValRing c.1 c.2 := (toVal c.1 c.2).comp g
  have : IsLocalHom j := IsLocalHom.mk fun x hx =>
    isUnit_of_map_unit g x (isUnit_of_map_unit (toVal c.1 c.2) (g x) hx)
  have eq : j.ker = c.1.val.asIdeal.comap g :=
    congrArg (Ideal.comap g) (toVal_ker c.1 c.2)
  have hj : j.ker.height = 1 := eq ▸ by rw [hc.height hi]; exact c.1.property
  rw [← toVal_ker c.1 c.2] at hc
  exact exists_unique_attached hd (V := ValRing c.1 c.2) j hj
    (hc.comp (W := ValRing c.1 c.2) (j := toVal c.1 c.2) (toVal_clear _ _))

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
