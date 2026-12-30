/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportSequence
public import Nyll.SchemeTheory.Nisnevich.HenselianEvaluation

/-! # Vanishing over a discrete valuation ring

Excision at the closed point gives cohomological dimension at most
one. In positive Milnor degree the connecting map is surjective, so
even ordinary degree-one cohomology vanishes.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite RingMilnor CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (p : Spec (.of R) ⟶ X) [Etale p] (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

/-- Every positive-degree class on a DVR comes from its closed point. -/
theorem forgetSupport_surjective (n : ℕ) :
    Function.Surjective (forgetSupport G (puncture p F) (n + 1)) := by
  intro a
  apply (res_eq_zero_iff (puncture p F) a).mp
  exact cohomology_eq_zero_of_field (Iso.refl (Spec (.of F))) _

/-- Cohomology in degree at least two supported at the closed point vanishes. -/
theorem supported_succ_succ_eq_zero (n : ℕ) (c : supported (puncture p F) G (n + 2)) :
    c = 0 := by
  obtain ⟨C, hc⟩ := Chart.exists_zero_restriction p (n + 1)
    (forgetSupport G (puncture p F) (n + 2) c)
  let D := puncture (C.structureMap p) (FractionRing C.S)
  let c' := supportMap G D (puncture p F) (C.fractionOver p F) (C.over p)
    (C.fractionOver_puncture p F) (n + 2) c
  have h : forgetSupport G D (n + 2) c' = 0 :=
    (forgetSupport_map _ _ _ _ _ c).trans hc
  obtain ⟨b, hb⟩ := (forgetSupport_eq_zero_iff D (n := n + 1) c').mp h
  apply (C.supportMap_bijective p F G (n + 2)).injective
  rw [map_zero]
  exact hb.symm.trans ((congrArg _ (cohomology_eq_zero_of_field
    (Iso.refl (Spec (.of (FractionRing C.S)))) b)).trans (map_zero _))

/-- An arbitrary Nisnevich abelian sheaf has no cohomology in degrees
above one at a DVR test object. -/
theorem cohomology_succ_succ_eq_zero (n : ℕ) (a : cohomology (Etale.mk p) G (n + 2)) :
    a = 0 := by
  obtain ⟨c, rfl⟩ := forgetSupport_surjective p (FractionRing R) (n + 1) a
  rw [supported_succ_succ_eq_zero p (FractionRing R) n c, map_zero]

theorem cohomology_one_eq_zero (n : ℕ)
    (a : cohomology (Etale.mk p) (absolute (symbolsFunctor (n + 1)) X) 1) :
    a = 0 := by
  obtain ⟨c, rfl⟩ := forgetSupport_surjective p (FractionRing R) 0 a
  exact forgetSupport_eq_zero _ _ _ c

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
