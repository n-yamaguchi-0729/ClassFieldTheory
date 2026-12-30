/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenFlagIndependent
public import Nyll.SchemeTheory.RingTheory.RegularSectionQuotient

/-! # Regular curves on surface sections of a local scheme -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

open IsRegularLocalRing

variable {R : Type u} [CommRing R] {J P : Ideal R}

attribute [local instance] IsRegularLocalRing.isDomain

theorem exists_flag_of_regularSection [IsRegularLocalRing R] (hd : ringKrullDim R = 2)
    (h : RegularSection P 1) : ∃ f : ParameterFlag R, f.branch.val.asIdeal = P := by
  obtain ⟨t, ht⟩ := h.curve_equation hd
  obtain ⟨s, hs⟩ := h.curve_parameter
  exact ⟨ParameterFlag.ofPair hd t s (by rw [ht, hs]), ht⟩

/-- The curve of a two-step flag on a quotient, viewed in the ambient ring. -/
abbrev flagIdeal (J : Ideal R) [IsRegularLocalRing (R ⧸ J)]
    (f : ParameterFlag (R ⧸ J)) : Ideal R :=
  f.branch.val.asIdeal.comap (Ideal.Quotient.mk J)

theorem regularSection_flagIdeal (J : Ideal R) [IsRegularLocalRing (R ⧸ J)]
    (f : ParameterFlag (R ⧸ J)) : RegularSection (flagIdeal J f) 1 := by
  let p := f.branch.val.asIdeal
  let m := Ideal.Quotient.mk J
  let r := (Ideal.Quotient.mk p).comp m
  have he : RingHom.ker r = flagIdeal J f := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have hr : Function.Surjective r := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  let e := RingHom.quotientKerEquivOfSurjective hr
  obtain ⟨ha, hb⟩ := ((isDiscreteValuationRing_tfae ((R ⧸ J) ⧸ p)).out 1 3).mp
    (show ∃ _ : IsDomain ((R ⧸ J) ⧸ p), IsDiscreteValuationRing ((R ⧸ J) ⧸ p)
      from ⟨inferInstance, f.dvr⟩)
  rw [← he]
  exact ⟨IsRegularLocalRing.of_ringEquiv e.symm, by
    rw [ringKrullDim_eq_of_ringEquiv e, hb, Nat.cast_one]⟩

/-- Every regular curve through a surface section is represented by a flag
of the surface, including when the ambient dimension is greater than two. -/
theorem exists_flagIdeal (hj : RegularSection J 2) (hp : RegularSection P 1) (i : J ≤ P) :
    letI := hj.1
    ∃ f : ParameterFlag (R ⧸ J), flagIdeal J f = P := by
  let := hj.1
  have hd : ringKrullDim (R ⧸ J) = 2 := by rw [hj.2, Nat.cast_ofNat]
  obtain ⟨f, hf⟩ := exists_flag_of_regularSection hd (hp.quotient i)
  exact ⟨f, by rw [flagIdeal, hf, Ideal.comap_map_of_surjective _
    Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_of_le_left i]⟩

end AlgebraicGeometry.RingMilnor.Surface.Gersten
