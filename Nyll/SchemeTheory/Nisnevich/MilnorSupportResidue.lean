/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportBoundary

/-! # Residues in degree-one Milnor cohomology with supports

Kill the image in ordinary cohomology on a pointed chart. There the
class is a boundary, and its tame residue descends to the original
residue field. This gives a boundary downstairs by excision.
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
    (n : ℕ)

local notation "G" => absolute (symbolsFunctor (n + 1)) X

theorem exists_sectionBoundary_of_forget_zero
    (c : supported (puncture p F) (G) 1) (hc : forgetSupport (G) (puncture p F) 1 c = 0) :
    ∃ x, sectionBoundary p F n x = c := by
  obtain ⟨a, ha⟩ := (forgetSupport_eq_zero_iff (puncture p F) (n := 0) c).mp hc
  obtain ⟨x, hx⟩ := (affineClass_bijective_of_field (n + 1) (atFraction p F)).surjective
    (cohomologyZeroEquiv _ _ a)
  refine ⟨x, ?_⟩
  rw [sectionBoundary, AddMonoidHom.comp_apply, hx]
  change connecting (G) (puncture p F) 0
    ((cohomologyZeroEquiv _ _).symm (cohomologyZeroEquiv _ _ a)) = c
  rw [AddEquiv.symm_apply_apply, ha]

theorem sectionBoundary_surjective :
    Function.Surjective (sectionBoundary p F n) := by
  intro c
  obtain ⟨C, hc⟩ := Chart.exists_zero_restriction p 0 (forgetSupport (G) (puncture p F) 1 c)
  let D := puncture (C.structureMap p) (FractionRing C.S)
  let c' := supportMap (G) D (puncture p F) (C.fractionOver p F) (C.over p)
    (C.fractionOver_puncture p F) 1 c
  have h : forgetSupport (G) D 1 c' = 0 :=
    (forgetSupport_map D (puncture p F) (C.fractionOver p F) (C.over p)
      (C.fractionOver_puncture p F) c).trans hc
  obtain ⟨y, hy⟩ := exists_sectionBoundary_of_forget_zero _ _ n c' h
  obtain ⟨z, hz⟩ := (C.residue_map_bijective n).surjective (tameResidue C.S (FractionRing C.S) n y)
  obtain ⟨x, rfl⟩ := tameResidue_surjective R F n z
  refine ⟨x, (C.supportMap_bijective p F (G) 1).injective ?_⟩
  refine (C.sectionBoundary_fractionMap p F n x).symm.trans (Eq.trans ?_ hy)
  rw [← sub_eq_zero, ← map_sub, sectionBoundary_eq_zero_iff, map_sub, C.tame_fractionMap F n x,
    hz, sub_self]

/-- The quotient of rational Milnor classes by integral classes is the
degree-one cohomology group supported at the closed point. -/
def rationalQuotientEquiv :
    (K F (n + 1) ⧸ (RingMilnor.map (algebraMap R F) (n + 1)).range) ≃+
      supported (puncture p F) (G) 1 :=
  (QuotientAddGroup.quotientAddEquivOfEq (sectionBoundary_ker p F n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (sectionBoundary p F n)
      (sectionBoundary_surjective p F n))

theorem rationalQuotientEquiv_mk (a : K F (n + 1)) :
    rationalQuotientEquiv p F n (QuotientAddGroup.mk a) = sectionBoundary p F n a := rfl

/-- The first residue isomorphism for an arbitrary discrete valuation ring. -/
def residueEquiv :
    supported (puncture p F) (G) 1 ≃+ K (ResidueField R) n :=
  (rationalQuotientEquiv p F n).symm.trans (tameResidueEquiv R F n)

theorem residueEquiv_sectionBoundary (x : K F (n + 1)) :
    residueEquiv p F n (sectionBoundary p F n x) = tameResidue R F n x := by
  rw [← rationalQuotientEquiv_mk, residueEquiv, AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply, tameResidueEquiv_mk]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
