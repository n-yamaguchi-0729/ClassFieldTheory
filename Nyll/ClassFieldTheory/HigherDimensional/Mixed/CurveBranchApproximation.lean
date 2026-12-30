/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ClosedCurve
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.BoundaryPower
public import Nyll.SchemeTheory.Nisnevich.CurvePrincipalCycle
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportComponentApproximation

/-! # Weak approximation along an arithmetic prime divisor

On a curve meeting the given open, congruence classes may be prescribed
independently at its intersections with the boundary. The congruences
are those of the original curve, including its singular points. -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor RingMilnor.Surface Puncture MilnorSupport

attribute [local instance] isIntegral_integralComponentAt

variable {X : Scheme.{u}} {U : X.Opens}
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsSeparated q] [LocallyOfFiniteType q] [QuasiCompact q]
    (c : PointOne X) (hu : c.val ∈ U) (hc : coheight c.val = 1) (I : Modulus U)

include q hu in
theorem exists_branch_approximation (a : closedPoints X → K (X.residueField c.val) 1) :
    ∃ b : K (X.residueField c.val) 1,
      ∀ (x : closedPoints X) (_ : x.val ∈ I.val.support) (hs : c.val ⤳ x.val),
        let t : Branch x.val := ⟨c.val, hs, hc⟩
        t.unitOfPrime t.prime t.point_prime (b - a x) ∈
          branchPrincipal (I.val.stalkIdeal x.val) t.prime := by
  have := q.arithmetic_noetherian
  let C : ClosedCurve q := ⟨integralComponentAt c.val, inferInstance, pointOne_dimension c,
    inferInstance⟩
  have : C.normalized.IsSeparated := ⟨by rw [← Limits.terminal.comp_from C.base]; infer_instance⟩
  have : IsFinite (show C.normalized ⟶ (integralComponentAt c.val).subscheme from C.normalize) :=
    inferInstanceAs (IsFinite C.normalize)
  have hp := (isModulus_iff U _).mp I.property _ hu
  exact exists_component_branch_approximation I.val c hp hc C.normalize
    C.isBirational_normalize a

include q hu in
theorem exists_branch_approximation_at (x : closedPoints X) (hx : x.val ∈ I.val.support)
    (hs : c.val ⤳ x.val) (a : K (X.residueField c.val) 1) :
    ∃ b : K (X.residueField c.val) 1,
      (let t : Branch x.val := ⟨c.val, hs, hc⟩
       t.unitOfPrime t.prime t.point_prime (b - a) ∈
         branchPrincipal (I.val.stalkIdeal x.val) t.prime)
      ∧ ∀ (y : closedPoints X), y ≠ x → y.val ∈ I.val.support → ∀ h : c.val ⤳ y.val,
        let t : Branch y.val := ⟨c.val, h, hc⟩
        t.unitOfPrime t.prime t.point_prime b ∈
          branchPrincipal (I.val.stalkIdeal y.val) t.prime := by
  classical
  obtain ⟨b, hb⟩ := exists_branch_approximation q c hu hc I (fun y => if y = x then a else 0)
  refine ⟨b, ?_, fun y hy hy' h => ?_⟩
  · simpa only [↓reduceIte] using hb x hx hs
  · simpa only [hy, ↓reduceIte, sub_zero] using hb y hy' h

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
