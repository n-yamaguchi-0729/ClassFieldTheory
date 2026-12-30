/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureIntegralComponent
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceCongruence
import Nyll.SchemeTheory.Divisors.ArithmeticBoundaryEtale

/-! # Comparing the principal units of a curve and its local branch

At a point of a prime divisor the congruence condition on a rational
function is precisely the one in the quotient of the surface stalk.
This uses the ring of the divisor itself, even at a singular point. -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Order Stacks.Chow RingMilnor RingMilnor.Surface Puncture

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

theorem principal_equiv_iff {R S F E : Type u}
    [CommRing R] [CommRing S] [Field F] [Field E] [Algebra R F] [Algebra S E]
    (e : R ≃+* S) (f : F ≃+* E)
    (hf : ∀ r, f (algebraMap R F r) = algebraMap S E (e r))
    (J : Ideal R) (x : Fˣ) (y : Eˣ) (hy : f (x : F) = (y : E)) :
    x ∈ DVR.principal F J ↔ y ∈ DVR.principal E (J.map e.toRingHom) := by
  rw [DVR.mem_principal, DVR.mem_principal]
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨Units.map e.toRingHom.toMonoidHom a, ?_, ?_⟩
    · change e (a : R) - 1 ∈ _
      rw [← map_one e, ← map_sub]
      exact Ideal.mem_map_of_mem _ ha
    · exact (hf (a : R)).symm.trans ((congrArg f he).trans hy)
  · rintro ⟨b, hb, he⟩
    obtain ⟨a, rfl⟩ := (Units.mapEquiv e.toMulEquiv).surjective b
    refine ⟨a, ?_, f.injective ((hf _).trans (he.trans hy.symm))⟩
    change e (a : R) - 1 ∈ _ at hb
    rw [← map_one e, ← map_sub] at hb
    obtain ⟨b, hb, he⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hb
    exact e.injective he ▸ hb

variable {X : Scheme.{u}} (I : X.IdealSheafData)
    (x : X) (p : HeightOnePrime (X.presheaf.stalk x))

local notation "z" => pointOfHeightOnePrime p
local notation "C" => integralComponentAt (pointOfHeightOnePrime p)
local notation "w" => closurePointOfHeightOnePrime p

theorem map_stalkIdeal_branch :
    ((I.stalkIdeal x).map (Ideal.Quotient.mk p.val.asIdeal)).map
        (quotEquivStalkClosurePointOfHeightOnePrime p).toRingHom =
      (I.comap (C).subschemeι).stalkIdeal (w) := by
  rw [IdealSheafData.stalkIdeal_comap, Ideal.map_map]
  rfl

theorem stalkBranchEquiv_mem_branchPrincipal_iff (b : K (X.residueField (z)) 1) :
    stalkBranchEquiv x p b ∈ branchPrincipal (I.stalkIdeal x) p ↔
      (curveFunction (z) b).toMul ∈ DVR.principal (C).subscheme.functionField
        ((I.comap (C).subschemeι).stalkIdeal (w)) := by
  rw [← map_stalkIdeal_branch I x p]
  let e := quotEquivStalkClosurePointOfHeightOnePrime p
  let f := (ResidueField.mapEquiv (localizationEquivStalkOfHeightOnePrime p)).trans
    (functionFieldIntegralComponentEquiv (z)).symm
  refine principal_equiv_iff e f
    (functionFieldIntegralComponentEquiv_symm_residueField_mapEquiv_algebraMap p)
    _ (stalkBranchEquiv x p b).toMul _ ?_
  exact congrArg (functionFieldIntegralComponentEquiv (z)).symm
    (stalkBranchEquiv_back x p b)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
