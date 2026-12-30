/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupBirational
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenResidue
public import Nyll.SchemeTheory.Nisnevich.MilnorTameNaturality

/-! # Comparing the tame residues along a nonexceptional divisor -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- A generically birational map inducing an isomorphism at the given height-one primes. -/
structure Along {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (p : HeightOnePrime R) (q : HeightOnePrime S) : Prop where
  /-- The ambient map is injective. -/
  inj : Function.Injective f
  /-- The image of the upper generic point. -/
  comap : p.val.asIdeal = q.val.asIdeal.comap f
  /-- A denominator can be chosen away from the upper divisor. -/
  clear : Clears f q.val.asIdeal

variable {S : Type u} [CommRing S] [IsDomain S] {f : R →+* S}

omit [IsDomain R] [IsNoetherianRing R] in
theorem fractionMap_apply (hf : Function.Injective f) (r : R) :
    IsFractionRing.map (K := FractionRing R) (L := FractionRing S) hf
        (algebraMap R (FractionRing R) r) = algebraMap S (FractionRing S) (f r) :=
  IsLocalization.map_eq _ _

namespace Along

variable {p : HeightOnePrime R} {q : HeightOnePrime S} (h : Along f p q)

/-- The induced map of the local rings at the generic points. -/
abbrev localMap : At p →+* At q :=
  Localization.localRingHom _ _ _ h.comap

omit [IsDomain R] [IsNoetherianRing R] [IsDomain S] in
theorem localMap_base (r : R) :
    h.localMap (algebraMap R (At p) r) = algebraMap S (At q) (f r) :=
  Localization.localRingHom_to_map _ _ _ _ _

omit [IsDomain R] [IsNoetherianRing R] in
theorem local_bijective : Function.Bijective h.localMap :=
  h.clear.local_bijective h.inj h.comap

omit [IsDomain R] [IsNoetherianRing R] in
theorem residue_bijective : Function.Bijective (ResidueField.map h.localMap) := by
  refine ⟨(ResidueField.map h.localMap).injective, fun x => ?_⟩
  obtain ⟨b, rfl⟩ := residue_surjective x
  obtain ⟨a, rfl⟩ := h.local_bijective.surjective b
  exact ⟨residue (At p) a, rfl⟩

/-- The isomorphism of function fields of the two divisors. -/
def curveEquiv : Kappa p ≃+* Kappa q :=
  RingEquiv.ofBijective _ h.residue_bijective

omit [IsDomain R] [IsNoetherianRing R] in
theorem curveEquiv_base (r : R) :
    h.curveEquiv (algebraMap R (Kappa p) r) = algebraMap S (Kappa q) (f r) := by
  rw [IsScalarTower.algebraMap_apply R (At p) (Kappa p),
    IsScalarTower.algebraMap_apply S (At q) (Kappa q)]
  exact congrArg (residue (At q)) (h.localMap_base r)

omit [IsNoetherianRing R] in
theorem field_square (r : At p) :
    IsFractionRing.map (K := FractionRing R) (L := FractionRing S) h.inj
        (algebraMap (At p) (FractionRing R) r) =
      algebraMap (At q) (FractionRing S) (h.localMap r) := by
  have e : (IsFractionRing.map (K := FractionRing R) (L := FractionRing S) h.inj).comp
      (algebraMap (At p) (FractionRing R)) =
      (algebraMap (At q) (FractionRing S)).comp h.localMap := by
    apply IsLocalization.ringHom_ext p.val.asIdeal.primeCompl
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
      fractionMap_apply, localMap_base]
  exact DFunLike.congr_fun e r

variable [IsNoetherianRing S] [IsIntegrallyClosed R] [IsIntegrallyClosed S]

attribute [local instance] dvr

/-- A strict transform does not change the first residue. -/
theorem residues_map (n : ℕ) (z : K (FractionRing R) (n + 2)) :
    residues S n (RingMilnor.map (IsFractionRing.map h.inj) (n + 2) z) q =
      RingMilnor.map h.curveEquiv.toRingHom (n + 1) (residues R n z p) :=
  DFunLike.congr_fun (tameResidue_naturality_of_unramified h.localMap
    (IsFractionRing.map h.inj) h.field_square
    (map_maximalIdeal_of_surjective h.localMap h.local_bijective.surjective) (n + 1)) z

end Along

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
