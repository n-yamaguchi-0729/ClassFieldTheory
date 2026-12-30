/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativePoint
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceInterior

/-! # A presentation of relative Milnor cohomology on a normal curve

On the boundary the local summands are the fractional congruence
quotients. In the interior they are the ordinary residue groups.
Under these identifications the generic differential is the pair
of the diagonal map and the interior tame residues.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order
open scoped DirectSum

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormal X]
    (hd : height (genericPoint X) = 1) (I : X.IdealSheafData)
    (hi : genericPoint X ∉ I.support) (n : ℕ)

local notation "M" => relative (symbolsFunctor (n + 1)) I
local notation "L" => ⨁ x : closedPoints X, PointH (M) x.val 1

/-- Split the point groups into the boundary and the interior terms
with their respective Milnor coordinates. -/
def relativeSupportEquiv : (L) ≃+ BoundaryTerms I n × InteriorTerms I n :=
  let : Finite (Boundary I) := boundary_finite hd I hi
  (splitSum (fun x : closedPoints X => PointH (M) x.val 1)
    (fun x => x.val ∈ I.support)).trans
      ((AddEquiv.piCongrRight fun x : Boundary I =>
        relativePointEquiv hd I hi x.val x.property (Nat.succ_pos n)).prodCongr
        (DirectSum.congrAddEquiv fun x : Interior I =>
          relativeInteriorEquiv hd I x.val x.property n))

theorem relativeSupportEquiv_fst (b : L) (x : Boundary I) :
    (relativeSupportEquiv hd I hi n b).1 x =
      relativePointEquiv hd I hi x.val x.property (Nat.succ_pos n) (b x.val) := rfl

theorem relativeSupportEquiv_snd (b : L) (x : Interior I) :
    (relativeSupportEquiv hd I hi n b).2 x =
      relativeInteriorEquiv hd I x.val x.property n (b x.val) := rfl

theorem relativeSupportEquiv_differential (a : K X.functionField (n + 1)) :
    relativeSupportEquiv hd I hi n (curveRelativeDifferential hd hi (n + 1) a) =
      relativeRelations hd I n a := by
  apply Prod.ext
  · funext x
    exact relativePointEquiv_curveRelativeDifferential hd I hi x.val x.property (Nat.succ_pos n) a
  · apply DirectSum.ext
    intro x
    exact (relativeInteriorEquiv_curveRelativeDifferential hd I hi x.val x.property n a).trans
      (interiorResidues_apply hd I n a x).symm

theorem relativeSupportEquiv_range :
    (curveRelativeDifferential hd hi (n + 1)).range.map
      (relativeSupportEquiv hd I hi n).toAddMonoidHom = (relativeRelations hd I n).range := by
  rw [AddMonoidHom.map_range]
  exact congrArg AddMonoidHom.range
    (AddMonoidHom.ext (relativeSupportEquiv_differential hd I hi n))

/-- The presentation of relative Milnor cohomology using all closed points. -/
def relativePresentation :
    ((BoundaryTerms I n × InteriorTerms I n) ⧸ (relativeRelations hd I n).range) ≃+
      Sheaf.H.{u + 1} (M) 1 :=
  (QuotientAddGroup.congr _ _ (relativeSupportEquiv hd I hi n)
    (relativeSupportEquiv_range hd I hi n)).symm.trans
      (curveRelativeCohomologyEquiv hd hi (n + 1))

theorem relativePresentation_mk (b : BoundaryTerms I n × InteriorTerms I n) :
    relativePresentation hd I hi n (QuotientAddGroup.mk b) =
      localToGlobal (M) 1 ((relativeSupportEquiv hd I hi n).symm b) := rfl

theorem relativePresentation_support (b : L) :
    relativePresentation hd I hi n (QuotientAddGroup.mk (relativeSupportEquiv hd I hi n b)) =
      localToGlobal (M) 1 b := by
  rw [relativePresentation_mk, AddEquiv.symm_apply_apply]

variable [X.IsSeparated]

/-- On a separated curve the interior terms suffice, provided the
relations satisfy all boundary congruences. -/
def relativeInteriorCohomologyEquiv :
    (InteriorTerms I n ⧸ interiorRelations hd I n) ≃+ Sheaf.H.{u + 1} (M) 1 :=
  (relativeInteriorPresentation hd I hi n).trans (relativePresentation hd I hi n)

theorem relativeInteriorCohomologyEquiv_mk (b : InteriorTerms I n) :
    relativeInteriorCohomologyEquiv hd I hi n (QuotientAddGroup.mk b) =
      localToGlobal (M) 1 ((relativeSupportEquiv hd I hi n).symm (0, b)) := rfl

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
