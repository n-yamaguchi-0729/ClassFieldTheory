/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauStalkField
public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormDimension

import StacksFrontier.RingTheory.RegularLocalRing.Basic
import StacksFrontier.RingTheory.CohenMacaulay.Dimension

/-! # Height-one primes of a local surface section -/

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

open RingMilnor RingMilnor.Surface

namespace Section

variable {J : Ideal (X.presheaf.stalk x)} (hj : RegularSection J 2)

local notation "S" => (R) ⧸ J
local notation "j" => (PrimeSpectrum.mk J hj.isPrime : PrimeSpectrum (R))

section Ring

variable {A : Type u} [CommRing A] (I : Ideal A) (q : PrimeSpectrum (A ⧸ I))

/-- A prime of the section, viewed as a prime of the ambient space. -/
abbrev overPrime := PrimeSpectrum.comap (Ideal.Quotient.mk I) q

theorem le_overPrime (hI : I.IsPrime) :
    (⟨I, hI⟩ : PrimeSpectrum A) ≤ overPrime I q := by
  intro a ha
  exact show Ideal.Quotient.mk I a ∈ q.asIdeal from by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact q.asIdeal.zero_mem

/-- The two quotient models of the same curve local ring. -/
def quotientEquiv : (A ⧸ (overPrime I q).asIdeal) ≃+* ((A ⧸ I) ⧸ q.asIdeal) := by
  let f := (Ideal.Quotient.mk q.asIdeal).comp (Ideal.Quotient.mk I)
  have he : RingHom.ker f = (overPrime I q).asIdeal := by
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  exact (Ideal.quotEquivOfEq he.symm).trans (RingHom.quotientKerEquivOfSurjective hf)

theorem quotientEquiv_mk (a : A) :
    quotientEquiv I q (Ideal.Quotient.mk (overPrime I q).asIdeal a) =
      Ideal.Quotient.mk q.asIdeal (Ideal.Quotient.mk I a) := rfl

end Ring

include hj in
theorem dimension : ringKrullDim (S) = 2 := by
  rw [hj.2, Nat.cast_ofNat]

include hj in
theorem overPrime_dimension (p : HeightOnePrime ((X.presheaf.stalk x) ⧸ J)) :
    ringKrullDim ((R) ⧸ (overPrime J p.val).asIdeal) = 1 := by
  have := hj.1
  exact (ringKrullDim_eq_of_ringEquiv (quotientEquiv J p.val)).trans
    (Gersten.curveDimension (dimension hj) p)

variable [IsRegularLocalRing (X.presheaf.stalk x)] (hd : coheight x = ((r + 2 : ℕ) : ℕ∞))

/-- Generic point of a curve on a regular local surface section. -/
def branch (p : HeightOnePrime ((X.presheaf.stalk x) ⧸ J)) : Stratum x (r + 1) :=
  ⟨X.fromSpecStalk x (overPrime J p.val), specializes_fromSpecStalk x _,
    coheight_of_quotient_dimension (s := 1) hd (overPrime J p.val)
      ((overPrime_dimension hj p).trans Nat.cast_one.symm)⟩

theorem specializes (p : HeightOnePrime ((X.presheaf.stalk x) ⧸ J)) :
    (sectionPoint hd hj).val ⤳ (branch hj hd p).val :=
  ((PrimeSpectrum.le_iff_specializes (j) (overPrime J p.val)).mp
    (le_overPrime J p.val hj.isPrime)).map (X.fromSpecStalk x).continuous

theorem branch_injective : Function.Injective (branch hj hd) := by
  intro p q h
  have e : X.fromSpecStalk x (overPrime J p.val) = X.fromSpecStalk x (overPrime J q.val) :=
    congrArg (fun y : Stratum x (r + 1) => y.val) h
  exact Subtype.ext (PrimeSpectrum.comap_injective_of_surjective (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective ((X.fromSpecStalk x).isEmbedding.injective e))

end Section

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
