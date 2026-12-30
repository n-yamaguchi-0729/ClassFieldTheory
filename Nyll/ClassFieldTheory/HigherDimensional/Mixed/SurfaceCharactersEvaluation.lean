/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharacters
public import Nyll.SchemeTheory.Nisnevich.PunctureGenericDiagonal
public import Nyll.SchemeTheory.Nisnevich.PunctureRelativeDiagonal

/-! # Evaluation of a family of curve functions at a boundary point -/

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

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable [IsIntegral X] [IsNoetherian X] [JacobsonSpace X]
    (hd : topologicalKrullDim X = 2) (I : Modulus U) (hI : I.val.support = U.compl)

local notation "M" => (modulusSystem q p)
local notation "Q" => (modulusFamily q p)
local notation "H" => KatoSaito.Surface.coheight_closedPoint q hd

open scoped DirectSum

attribute [local instance] IsNormal.stalk_normal

variable [IsNormal X]

local notation "F" => absolute (symbolsFunctor 2) X
local notation "C" => ⨁ c : PointOne X, PointH F c.val 1
local notation "χ" => surfaceCharacters q p hd I hI

variable (x : Boundary I.val)

local notation "J" => I.val.stalkIdeal x.val.val

/-- Restrict the curve family to the branches through a boundary point and
evaluate the characters of the branches meeting the open. -/
def surfaceBoundaryEvaluation : (C) →+ (M).X (OrderDual.toDual I) :=
  (branchEvaluation (J) ((χ) x)).comp ((restrictResidues (J)).comp
    ((residueEquiv ((H) x.val)).toAddMonoidHom.comp
      (localizeCurves (H) (F) x.val 1)))

local notation "E" => surfaceBoundaryEvaluation q p hd I hI

theorem surfaceBoundaryEvaluation_diagonal (a : K X.functionField 2) :
    (E) x (genericDiagonal (H) (F) ((milnorGenericEquiv X 2).symm a)) =
      surfaceCharacter I.val (χ) x a := by
  rw [surfaceBoundaryEvaluation, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, localizeCurves_genericDiagonal, AddEquiv.coe_toAddMonoidHom,
    residueEquiv_supportDiagonal, AddEquiv.apply_symm_apply]
  rfl

variable (c : PointOne X)

local notation "i" => DirectSum.of (fun r : PointOne X => PointH F r.val 1)

open Classical in
theorem surfaceBoundaryEvaluation_nonincident (hs : ¬ c.val ⤳ x.val.val) (a : PointH (F) c.val 1) :
    (E) x ((i) c a) = 0 := by
  rw [surfaceBoundaryEvaluation, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, localizeCurves, AddMonoidHom.comp_apply,
    curveRestriction_nonincident (H) c hs, map_zero, map_zero, map_zero, map_zero]

variable (hs : c.val ⤳ x.val.val)

local notation "w" => incident ((H) x.val) c hs

open Classical in
private theorem surfaceBoundaryEvaluation_incident (a : PointH (F) c.val 1) :
    (E) x ((i) c a) =
      branchEvaluation (J) ((χ) x) (restrictResidues (J)
        (single (w).prime ((w).unitEquiv a))) := by
  rw [surfaceBoundaryEvaluation, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, localizeCurves, AddMonoidHom.comp_apply,
    curveRestriction_of (H) c hs, branchSum_of, AddEquiv.coe_toAddMonoidHom,
    residueEquiv_includeBranch]

open Classical in
theorem surfaceBoundaryEvaluation_interior (hu : c.val ∈ U) (a : PointH (F) c.val 1) :
    letI := (w).dvr
    (E) x ((i) c a) =
      curveLocalSymbol q p c hu (KatoSaito.Surface.coheight_curve hd c) I x.val
        (outside_of_boundary I hI x) hs (codimOneResidueEquiv c.val 1 a) := by
  let := (w).dvr
  have hh : (w).val ∉ I.val.support := fun h => (surface_support_iff I hI _).mp h hu
  let t : InteriorPrime (J) := ⟨(w).prime, ((w).mem_support_iff I.val).not.mp hh⟩
  rw [surfaceBoundaryEvaluation_incident q p hd I hI x c hs]
  change branchEvaluation (J) ((χ) x) (putBranch (J) t ((w).unitEquiv a)) = _
  rw [branchEvaluation_putBranch, Branch.unitEquiv_apply]
  exact surfaceCharacters_unitOfPrime q p hd I hI x c hu hs t (w).point_prime _

open Classical in
theorem surfaceBoundaryEvaluation_outside (hu : c.val ∉ U) (a : PointH (F) c.val 1) :
    (E) x ((i) c a) = 0 := by
  by_cases h : c.val ⤳ x.val.val
  · let v := incident ((H) x.val) c h
    have hm := (v.mem_support_iff I.val).mp ((surface_support_iff I hI _).mpr hu)
    have hz : restrictResidues (J) (single v.prime (v.unitEquiv a)) = 0 := by
      apply DFinsupp.ext
      intro r
      exact single_apply_ne (fun he : v.prime = r.val => r.property (he ▸ hm)) (v.unitEquiv a)
    rw [surfaceBoundaryEvaluation_incident q p hd I hI x c h, hz, map_zero]
  exact surfaceBoundaryEvaluation_nonincident q p hd I hI x c h a

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
