/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauGeometric
public import Nyll.SchemeTheory.RingTheory.RegularSection

import StacksFrontier.RingTheory.RegularLocalRing.Basic
import StacksFrontier.RingTheory.CohenMacaulay.Dimension

/-! # Local strata as prime spectra of fixed height

At a regular point the complementary number is the dimension of the
quotient by the corresponding prime. -/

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

local notation "R" => X.presheaf.stalk x

/-- Prime ideals of fixed height in the local ring as local stratum points. -/
def stratumEquiv (x : X) (r : ℕ) :
    {P : PrimeSpectrum (X.presheaf.stalk x) // P.asIdeal.height = r} ≃ Stratum x r := by
  refine Equiv.ofBijective
    (fun P => ⟨X.fromSpecStalk x P.val, specializes_fromSpecStalk x P.val,
      (coheight_fromSpecStalk_eq_height x P.val).trans P.property⟩) ⟨?_, ?_⟩
  · exact fun _ _ h => Subtype.ext ((X.fromSpecStalk x).isEmbedding.injective
      (congrArg (fun y : Stratum x r => y.val) h))
  · intro p
    obtain ⟨P, he⟩ := exists_fromSpecStalk_eq p.property.1
    refine ⟨⟨P, ?_⟩, Subtype.ext he⟩
    exact (coheight_fromSpecStalk_eq_height x P).symm.trans
      ((congrArg coheight he).trans p.property.2)

theorem stratumEquiv_val (p : {P : PrimeSpectrum (X.presheaf.stalk x) // P.asIdeal.height = r}) :
    (stratumEquiv x r p).val = X.fromSpecStalk x p.val := rfl

variable [IsRegularLocalRing (X.presheaf.stalk x)]

theorem coheight_eq_add_quotient_dimension (p : PrimeSpectrum (X.presheaf.stalk x)) :
    (coheight x : WithBot ℕ∞) =
      ↑(coheight (X.fromSpecStalk x p)) + ringKrullDim ((R) ⧸ p.asIdeal) := by
  erw [coheight_fromSpecStalk_eq_height x p, ← ringKrullDim_stalk_eq_coheight]
  exact Module.IsMaximalCohenMacaulay.ringKrullDim_eq_height_add_ringKrullDim_quotient
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      (R)).2 p.asIdeal

theorem coheight_of_quotient_dimension (hd : coheight x = ((r + s : ℕ) : ℕ∞))
    (p : PrimeSpectrum (X.presheaf.stalk x)) (h : ringKrullDim ((R) ⧸ p.asIdeal) = s) :
    coheight (X.fromSpecStalk x p) = r := by
  have e := coheight_eq_add_quotient_dimension (x := x) p
  rw [h, hd, ← WithBot.coe_natCast, ← WithBot.coe_add, WithBot.coe_eq_coe, Nat.cast_add] at e
  exact le_antisymm
    ((ENat.add_le_add_iff_right (ENat.natCast_ne_top s)).mp e.ge)
    ((ENat.add_le_add_iff_right (ENat.natCast_ne_top s)).mp e.le)

/-- Generic point of a local section of dimension `s`. -/
def sectionPoint (hd : coheight x = ((r + s : ℕ) : ℕ∞))
    {P : Ideal (X.presheaf.stalk x)} (hp : RegularSection P s) : Stratum x r :=
  let p : PrimeSpectrum (R) := ⟨P, hp.isPrime⟩
  ⟨X.fromSpecStalk x p, specializes_fromSpecStalk x p, coheight_of_quotient_dimension hd p hp.2⟩

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
