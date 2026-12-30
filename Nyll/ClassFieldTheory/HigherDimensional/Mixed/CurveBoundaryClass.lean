/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveBoundaryDiagonal

/-! # Boundary symbols in the ambient modulus quotient

A rational function determines a class in the modulus quotient,
given by its principal cycle on the open. It factors through the
independent congruence quotients at omitted points. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] isIntegral_integralComponentAt open_cycle_jacobson normalized_jacobson

variable {X : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

open RingMilnor.Surface

variable [IsNoetherian X] [JacobsonSpace X] (c : PointOne X) (hu : c.val ∈ U)
    (hc : coheight c.val = 1) (I : Modulus U)

local notation "M" => (modulusSystem q p)
local notation "Q" => (modulusFamily q p)
local notation "D" => curveBoundaryDiagonal c hc I

/-- Class of the principal cycle restricted to the open. -/
def curvePrincipalClass :
    K (X.residueField c.val) 1 →+ (M).X (OrderDual.toDual I) :=
  ((Q).map (OrderDual.toDual I)).comp ((restrictCycle U).comp
    ((curvePrincipalCycle c).comp (curveFunction c.val).toAddMonoidHom))

theorem curvePrincipalClass_apply (a : K (X.residueField c.val) 1) :
    curvePrincipalClass q p c I a =
      (Q).map (OrderDual.toDual I) (restrictCycle U
        (curvePrincipalCycle c (curveFunction c.val a))) := rfl

include hu in
theorem curveBoundaryDiagonal_ker_le :
    (D).ker ≤ (curvePrincipalClass q p c I).ker := by
  intro a ha
  rw [curveBoundaryDiagonal_mem_ker] at ha
  rw [AddMonoidHom.mem_ker, curvePrincipalClass_apply, ← AddMonoidHom.mem_ker,
    modulusFamily_ker]
  exact curvePrincipalCycle_mem_modulusRelations_of_branch q p c hu hc I a
    (fun x hx hs => ha ⟨x, hx, hs⟩)

/-- The unique map on the product of congruence quotients whose
composite with the diagonal is the restricted principal cycle. -/
def curveBoundaryClass :
    CurveBoundaryTerms c hc I →+ (M).X (OrderDual.toDual I) :=
  (D).liftOfSurjective (curveBoundaryDiagonal_surjective c hu hc I q)
    ⟨curvePrincipalClass q p c I, curveBoundaryDiagonal_ker_le q p c hu hc I⟩

theorem curveBoundaryClass_diagonal (a : K (X.residueField c.val) 1) :
    curveBoundaryClass q p c hu hc I ((D) a) = curvePrincipalClass q p c I a :=
  (D).liftOfRightInverse_comp_apply _ _
    ⟨curvePrincipalClass q p c I, curveBoundaryDiagonal_ker_le q p c hu hc I⟩ a

theorem curveBoundaryClass_unique
    (g : CurveBoundaryTerms c hc I →+ (M).X (OrderDual.toDual I))
    (h : ∀ a, g ((D) a) = curvePrincipalClass q p c I a) :
    g = curveBoundaryClass q p c hu hc I := by
  apply DFunLike.ext
  intro b
  obtain ⟨a, rfl⟩ := curveBoundaryDiagonal_surjective c hu hc I q b
  rw [h, curveBoundaryClass_diagonal]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
