/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSectionPoint

/-! # Localizing a point closure at an intermediate point -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}

open Stacks.Chow IsRegularLocalRing

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable {s : ℕ}

open RingMilnor

namespace Section

variable (x : X) (j : PrimeSpectrum (X.presheaf.stalk x))
    (p : PrimeSpectrum (X.presheaf.stalk x ⧸ j.asIdeal))

local notation "R" => X.presheaf.stalk x
local notation "S" => (R) ⧸ j.asIdeal
local notation "w" => X.fromSpecStalk x j
local notation "v" => X.fromSpecStalk x (overPrime j.asIdeal p)
local notation "θ" => quotStalkEquivClosureStalk x j
local notation "Z" => IdealSheafData.subscheme (integralComponentAt (w))
local notation "ι" => IdealSheafData.subschemeι (integralComponentAt (w))
local notation "t" => fromSpecStalkClosurePoint x j

theorem specializes_over : (w) ⤳ (v) :=
  ((PrimeSpectrum.le_iff_specializes j (overPrime j.asIdeal p)).mp
    (le_overPrime _ p j.isPrime)).map (X.fromSpecStalk x).continuous

local notation "u₀" => pointClosurePoint (w) (Specializes.mem_closure (specializes_over x j p))

/-- The intermediate prime on the point closure, in its local coordinates. -/
abbrev closurePrime : PrimeSpectrum ((Z).presheaf.stalk (t)) :=
  PrimeSpectrum.comap (θ).symm.toRingHom p

theorem fromSpecStalk_closurePrime : (Z).fromSpecStalk (t) (closurePrime x j p) = u₀ := by
  apply (ι).isEmbedding.injective
  have he : PrimeSpectrum.comap ((ι).stalkMap (t)).hom (closurePrime x j p) =
      overPrime j.asIdeal p := by
    ext a
    change (θ).symm ((θ) (Ideal.Quotient.mk j.asIdeal a)) ∈ p.asIdeal ↔
      Ideal.Quotient.mk j.asIdeal a ∈ p.asIdeal
    rw [RingEquiv.symm_apply_apply]
  exact (congrArg (fun f : Spec ((Z).presheaf.stalk (t)) ⟶ X => f (closurePrime x j p))
    (SpecMap_stalkMap_fromSpecStalk (f := ι) (x := t)).symm).trans
      (congrArg (fun a : PrimeSpectrum (R) => X.fromSpecStalk x a) he)

theorem specializes_closure : (u₀) ⤳ (t) := by
  rw [← fromSpecStalk_closurePrime]
  exact specializes_fromSpecStalk _ _

local notation "A" => Localization.AtPrime p.asIdeal

/-- The geometric intermediate stalk is the localization of the section ring. -/
def localEquiv : (A) ≃+* ((Z).presheaf.stalk (u₀)) :=
  letI : Algebra ((Z).presheaf.stalk (t)) ((Z).presheaf.stalk (u₀)) :=
    ((Z).presheaf.stalkSpecializes (specializes_closure x j p)).hom.toAlgebra
  letI : IsLocalization (closurePrime x j p).asIdeal.primeCompl ((Z).presheaf.stalk (u₀)) :=
    isLocalization_stalk_of_specializes (specializes_closure x j p) (closurePrime x j p)
      (fromSpecStalk_closurePrime x j p)
  (IsLocalization.ringEquivOfRingEquiv
    (M := (closurePrime x j p).asIdeal.primeCompl) (T := p.asIdeal.primeCompl)
    ((Z).presheaf.stalk (u₀)) (A) (θ).symm
    ((θ).symm.map_primeCompl_comap_eq p.asIdeal)).symm

theorem localEquiv_algebraMap (a : S) :
    localEquiv x j p (algebraMap (S) (A) a) =
      (Z).presheaf.stalkSpecializes (specializes_closure x j p) ((θ) a) := by
  let : Algebra ((Z).presheaf.stalk (t)) ((Z).presheaf.stalk (u₀)) :=
    ((Z).presheaf.stalkSpecializes (specializes_closure x j p)).hom.toAlgebra
  have : IsLocalization (closurePrime x j p).asIdeal.primeCompl ((Z).presheaf.stalk (u₀)) :=
    isLocalization_stalk_of_specializes (specializes_closure x j p) (closurePrime x j p)
      (fromSpecStalk_closurePrime x j p)
  apply (localEquiv x j p).symm.injective
  rw [RingEquiv.symm_apply_apply]
  exact ((IsLocalization.ringEquivOfRingEquiv_eq («S» := ((Z).presheaf.stalk (u₀))) (Q := A)
    (M := (closurePrime x j p).asIdeal.primeCompl) (T := p.asIdeal.primeCompl)
    (j := (θ).symm) ((θ).symm.map_primeCompl_comap_eq p.asIdeal) ((θ) a)).trans
      (congrArg (algebraMap (S) (A)) ((θ).symm_apply_apply a))).symm

end Section

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
