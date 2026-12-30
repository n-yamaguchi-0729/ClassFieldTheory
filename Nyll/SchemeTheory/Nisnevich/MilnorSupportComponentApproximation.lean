/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportSingularApproximation
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportComponentBranch
import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType

/-! # Prescribing branch units on a singular prime divisor -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Order Stacks.Chow RingMilnor RingMilnor.Surface Puncture

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable {X Y : Scheme.{u}} (I : X.IdealSheafData)

theorem unitOfPrime_mem_branchPrincipal_iff {x : X} (w : Branch x)
    (r : HeightOnePrime (X.presheaf.stalk x))
    (e : heightOnePrimeEquivCoheightOneGenerization x r = w)
    (b : K (X.residueField w.val) 1) :
    w.unitOfPrime r e b ∈ branchPrincipal (I.stalkIdeal x) r ↔
      (curveFunction w.val b).toMul ∈ DVR.principal
        (integralComponentAt w.val).subscheme.functionField
        ((I.comap (integralComponentAt w.val).subschemeι).stalkIdeal
          (show (integralComponentAt w.val).subscheme from ⟨x, w.property.1.mem_closure⟩)) := by
  subst w
  exact stalkBranchEquiv_mem_branchPrincipal_iff I x r b

variable [IsNoetherian X] [IsIntegral Y] [IsNormal Y] [Y.IsSeparated]
    (p : PointOne X) (hp : p.val ∉ I.support) (hc : coheight p.val = 1)
    (f : Y ⟶ (integralComponentAt p.val).subscheme) [IsFinite f] (hb : IsBirational f)

local notation "C" => integralComponentAt p.val
local notation "j" => IdealSheafData.subschemeι (integralComponentAt p.val)

include hp hb in
theorem exists_component_branch_approximation (a : closedPoints X → K (X.residueField p.val) 1) :
    ∃ b : K (X.residueField p.val) 1,
      ∀ (x : closedPoints X) (_ : x.val ∈ I.support) (hs : p.val ⤳ x.val),
        let t : Branch x.val := ⟨p.val, hs, hc⟩
        t.unitOfPrime t.prime t.point_prime (b - a x) ∈
          branchPrincipal (I.stalkIdeal x.val) t.prime := by
  classical
  have : IsNoetherian (C).subscheme := LocallyOfFiniteType.isNoetherian (j)
  have : IsNoetherian Y := LocallyOfFiniteType.isNoetherian f
  have hd := (height_genericPoint_integralComponent p.val).trans p.property
  have hi : genericPoint (C).subscheme ∉ (I.comap (j)).support := by
    rw [IdealSheafData.support_comap]
    exact show (j) (genericPoint (C).subscheme) ∉ I.support from
      (show (j) (genericPoint (C).subscheme) = p.val from
        genericPointOf_integralComponentAt p.val).symm ▸ hp
  let e := (curveFunction p.val).trans (unitsEquiv _).symm
  let v : (C).subscheme → K (C).subscheme.functionField 1 := fun z =>
    if h : (j) z ∈ closedPoints X then e (a ⟨(j) z, h⟩) else 0
  obtain ⟨u, h⟩ := exists_rational_approximation hd f hb _ hi v
  obtain ⟨b, rfl⟩ := e.surjective u
  refine ⟨b, fun x hx hs => ?_⟩
  let z : (C).subscheme := ⟨x.val, hs.mem_closure⟩
  have hcz : z ∈ closedPoints (C).subscheme := by
    apply mem_closedPoints_iff.mpr
    have he := (mem_closedPoints_iff.mp x.property).preimage (j).continuous
    have he' : (j) ⁻¹' {(j) z} = {z} := Set.ext fun _ => (j).isClosedEmbedding.injective.eq_iff
    exact he' ▸ (show IsClosed ((j) ⁻¹' {(j) z}) from he)
  have hz : z ∈ (I.comap (j)).support := by
    rw [IdealSheafData.support_comap]
    exact hx
  have he : v z = e (a x) := dite_eq_left x.property
  have ha := h z hcz hz
  rw [he, ← map_sub, mem_fractionCongruence_one_iff, show e = (curveFunction p.val).trans
    (unitsEquiv _).symm from rfl,
    AddEquiv.trans_apply, AddEquiv.apply_symm_apply] at ha
  let t : Branch x.val := ⟨p.val, hs, hc⟩
  exact (unitOfPrime_mem_branchPrincipal_iff I t t.prime t.point_prime (b - a x)).mpr ha

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
