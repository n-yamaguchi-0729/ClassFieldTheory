/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportComponentDepth
public import Nyll.SchemeTheory.Nisnevich.PunctureBranchUnit

/-! # Simultaneous control at all closed points of a fixed divisor -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Order Stacks.Chow RingMilnor RingMilnor.Surface Puncture

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable {X Y : Scheme.{u}}

theorem unitOfPrime_eq_stalkBranchEquiv {x : X} (q : Branch x)
    (r : HeightOnePrime (X.presheaf.stalk x))
    (h : heightOnePrimeEquivCoheightOneGenerization x r = q)
    (b : K (X.residueField q.val) 1) :
    q.unitOfPrime r h b = stalkBranchEquiv x r
      ((show pointOfHeightOnePrime r = q.val from congrArg Subtype.val h).symm ▸ b) := by
  subst q
  rfl

variable [IsNoetherian X] [IsIntegral Y] [IsNormal Y]
    (I : X.IdealSheafData) (p : PointOne X)
    (hp : p.val ∉ I.support) (hc : coheight p.val = 1)
    (f : Y ⟶ (integralComponentAt p.val).subscheme) [IsFinite f] (hb : IsBirational f)

include hp in
theorem exists_component_branch_depth :
    ∃ N : ℕ, 0 < N ∧ ∀ (x : closedPoints X) (_ : x.val ∈ I.support)
      (hs : p.val ⤳ x.val) (b : K (X.residueField p.val) 1),
      componentPrincipal I p.val f hb N x.val b →
        let q : Branch x.val := ⟨p.val, hs, hc⟩
        q.unitOfPrime q.prime q.point_prime b ∈ branchPrincipal (I.stalkIdeal x.val) q.prime := by
  obtain ⟨N, hN, h⟩ := exists_component_principal_depth I p.val f hb p.property hp
  refine ⟨N, hN, fun x hx hs b ha => ?_⟩
  let q : Branch x.val := ⟨p.val, hs, hc⟩
  have he : pointOfHeightOnePrime q.prime = p.val := congrArg Subtype.val q.point_prime
  change q.unitOfPrime q.prime q.point_prime b ∈ _
  rw [unitOfPrime_eq_stalkBranchEquiv q q.prime q.point_prime b]
  exact h x.val x.property hx q.prime he b ha

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
