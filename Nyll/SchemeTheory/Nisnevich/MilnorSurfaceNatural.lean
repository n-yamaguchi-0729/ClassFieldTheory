/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceTransition

/-! # Naturality of the interior presentation

The comparison with Nisnevich cohomology commutes with relaxation
of the modulus and with forgetting it. The new interior entries
are zero, as their classes already vanished at the old boundary. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped DirectSum

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormal X]
    (hd : height (genericPoint X) = 1) {I J : X.IdealSheafData}
    (hi : genericPoint X ∉ I.support) (hj : genericPoint X ∉ J.support) (i : I ≤ J) (n : ℕ)

local notation "F" => symbolsFunctor (n + 1)
local notation "M" => relative (F) I
local notation "L" => ⨁ x : closedPoints X, PointH (M) x.val 1

/-- The point classes corresponding to a family with zero boundary components. -/
def interiorSupport : InteriorTerms I n →+ (L) :=
  (relativeSupportEquiv hd I hi n).symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _)

theorem interiorSupport_boundary (b : InteriorTerms I n) (x : closedPoints X)
    (hx : x.val ∈ I.support) : interiorSupport hd hi n b x = 0 := by
  apply (relativePointEquiv hd I hi x hx (Nat.succ_pos n)).injective
  rw [map_zero]
  exact congrArg (fun z : BoundaryTerms I n × InteriorTerms I n => z.1 ⟨x, hx⟩)
    ((relativeSupportEquiv hd I hi n).apply_symm_apply (0, b))

theorem interiorSupport_interior (b : InteriorTerms I n) (x : closedPoints X)
    (hx : x.val ∉ I.support) :
    interiorSupport hd hi n b x = (relativeInteriorEquiv hd I x hx n).symm (b ⟨x, hx⟩) := by
  apply (relativeInteriorEquiv hd I x hx n).injective
  rw [AddEquiv.apply_symm_apply]
  exact congrArg (fun z : BoundaryTerms I n × InteriorTerms I n => z.2 ⟨x, hx⟩)
    ((relativeSupportEquiv hd I hi n).apply_symm_apply (0, b))

theorem interiorSupport_relax (b : InteriorTerms I n) :
    localSumMap (relax (F) i) 1 (interiorSupport hd hi n b) =
      interiorSupport hd hj n (relaxInterior i n b) := by
  apply DirectSum.ext
  intro x
  change pointMap (relax (F) i) x.val 1 (interiorSupport hd hi n b x) = _
  by_cases hx : x.val ∈ I.support
  · rw [interiorSupport_boundary hd hi n b x hx, map_zero]
    by_cases hy : x.val ∈ J.support
    · exact (interiorSupport_boundary hd hj n _ x hy).symm
    · rw [interiorSupport_interior hd hj n _ x hy,
        relaxInterior_apply_zero i n b ⟨x, hy⟩ hx, map_zero]
  · have hy : x.val ∉ J.support := fun h => hx (IdealSheafData.support_antitone i h)
    rw [interiorSupport_interior hd hi n b x hx, interiorSupport_interior hd hj n _ x hy,
      relaxInterior_apply i n b ⟨x, hy⟩ hx]
    let := dvr_closedPoint hd x
    exact pointMap_relax_milnorPointInclusionEquiv_symm i hx hy
      ((pointResidueEquivCurve hd x n).symm (b ⟨x, hx⟩))

theorem interiorSupport_inclusion (b : InteriorTerms I n) :
    localSumMap (kernel.ι (reduce (F) I)) 1 (interiorSupport hd hi n b) =
      (curveDivisorEquiv hd n).symm (includeInterior n I b) := by
  apply (curveDivisorEquiv hd n).injective
  rw [AddEquiv.apply_symm_apply]
  apply DirectSum.ext
  intro x
  let := dvr_closedPoint hd x
  change pointResidueEquivCurve hd x n
    (pointMap (kernel.ι (reduce (F) I)) x.val 1 (interiorSupport hd hi n b x)) = _
  by_cases hx : x.val ∈ I.support
  · rw [interiorSupport_boundary hd hi n b x hx, map_zero, map_zero,
      includeInterior_apply_zero n b x hx]
  · rw [includeInterior_apply n b x hx, interiorSupport_interior hd hi n b x hx]
    exact (relativeInteriorEquiv hd I x hx n).apply_symm_apply _

variable [X.IsSeparated]

theorem relativeInteriorCohomologyEquiv_relax (b : InteriorTerms I n) :
    Sheaf.H.map (relax (F) i) 1
        (relativeInteriorCohomologyEquiv hd I hi n (QuotientAddGroup.mk b)) =
      relativeInteriorCohomologyEquiv hd J hj n (QuotientAddGroup.mk (relaxInterior i n b)) := by
  change Sheaf.H.map _ _ (localToGlobal _ _ (interiorSupport hd hi n b)) =
    localToGlobal _ _ (interiorSupport hd hj n (relaxInterior i n b))
  rw [localToGlobal_natural, interiorSupport_relax hd hi hj i]

theorem relativeInteriorCohomologyEquiv_inclusion (b : InteriorTerms I n) :
    Sheaf.H.map (kernel.ι (reduce (F) I)) 1
        (relativeInteriorCohomologyEquiv hd I hi n (QuotientAddGroup.mk b)) =
      (curveMilnorCohomologyEquiv hd n).symm (QuotientAddGroup.mk (includeInterior n I b)) := by
  change Sheaf.H.map _ _ (localToGlobal _ _ (interiorSupport hd hi n b)) = _
  rw [localToGlobal_natural, interiorSupport_inclusion, curveMilnorCohomologyEquiv_symm_mk]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
