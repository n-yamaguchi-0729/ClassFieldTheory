/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSectionPoint

import StacksFrontier.RingTheory.RegularLocalRing.Basic
import StacksFrontier.RingTheory.CohenMacaulay.Dimension

/-! # The curve points on a regular local surface section -/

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

variable [IsRegularLocalRing (X.presheaf.stalk x)] (hd : coheight x = ((r + 2 : ℕ) : ℕ∞))

private theorem dim_last {d : WithBot ℕ∞}
    (h : ((↑(r + 2 : ℕ) : ℕ∞) : WithBot ℕ∞) = ((↑(r + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) + d) :
    d = 1 := by
  induction d using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.add_bot] at h
    exact (WithBot.coe_ne_bot h).elim
  | coe d =>
    rw [← WithBot.coe_add, WithBot.coe_eq_coe, Nat.cast_succ] at h
    exact congrArg (fun t : ℕ∞ => (t : WithBot ℕ∞))
      ((ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top (r + 1))) h.symm)

include hj hd in
theorem height_of_coheight (p : PrimeSpectrum (X.presheaf.stalk x ⧸ J))
    (h : coheight (X.fromSpecStalk x (overPrime J p)) = ((r + 1 : ℕ) : ℕ∞)) :
    p.asIdeal.height = 1 := by
  have e := coheight_eq_add_quotient_dimension (x := x) (overPrime J p)
  rw [hd, h, ringKrullDim_eq_of_ringEquiv (quotientEquiv J p)] at e
  have := hj.1
  have g :=
    Module.IsMaximalCohenMacaulay.ringKrullDim_eq_height_add_ringKrullDim_quotient
      (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
        (S)).2 p.asIdeal
  rw [dimension hj, dim_last e, ← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_ofNat,
    WithBot.coe_eq_coe] at g
  exact ENat.add_left_injective_of_ne_top ENat.one_ne_top g.symm

/-- The local curves on the chosen section account for exactly the incident summands. -/
theorem mem_range_branch (y : Stratum x (r + 1)) :
    y ∈ Set.range (branch hj hd) ↔ (sectionPoint hd hj).val ⤳ y.val := by
  constructor
  · rintro ⟨p, rfl⟩
    exact specializes hj hd p
  intro h
  obtain ⟨P, hP⟩ := exists_fromSpecStalk_eq y.property.1
  have hs : X.fromSpecStalk x (j) ⤳ X.fromSpecStalk x P := by rw [hP]; exact h
  have hl : J ≤ P.asIdeal := (PrimeSpectrum.le_iff_specializes (j) P).mpr
    ((X.fromSpecStalk x).isEmbedding.isInducing.specializes_iff.mp hs)
  have hq : P ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk J)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact hl
  obtain ⟨p, rfl⟩ := hq
  refine ⟨⟨p, height_of_coheight hj hd p ?_⟩, Subtype.ext hP⟩
  exact (congrArg coheight hP).trans y.property.2

end Section

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
