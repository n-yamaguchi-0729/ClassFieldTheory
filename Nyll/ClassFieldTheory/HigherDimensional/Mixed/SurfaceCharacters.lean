/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveLocalSymbol
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceDimension
public import Nyll.SchemeTheory.Nisnevich.PunctureCurveFamily
public import Nyll.SchemeTheory.Nisnevich.PunctureInterior
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBoundaryPairing

/-! # Curve characters at the boundary of an arithmetic surface

A height-one prime of the local ring avoiding the modulus comes from
a unique integral curve meeting the open. Its local symbol takes values
in the ambient modulus quotient. -/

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

section Membership

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [JacobsonSpace X]
include hI

theorem surface_support_iff (y : X) : y ∈ I.val.support ↔ y ∉ U := by
  rw [hI]
  rfl

theorem outside_of_boundary (x : Boundary I.val) : x.val.val ∉ U := by
  exact (surface_support_iff I hI _).mp x.property

theorem mem_of_interiorPrime (x : Boundary I.val)
    (t : InteriorPrime (I.val.stalkIdeal x.val.val)) :
    pointOfHeightOnePrime t.val ∈ U := by
  by_contra h
  apply t.property
  apply (Puncture.mem_support_iff I.val x.val.val t.val).mp
  exact (surface_support_iff I hI _).mpr h

end Membership

/-- The characters of all the interior branches obtained from the curve local symbols. -/
def surfaceCharacters :
    SurfaceCharacters I.val ((M).X (OrderDual.toDual I)) := fun x t =>
  let w : Branch x.val.val := heightOnePrimeEquivCoheightOneGenerization x.val.val t.val
  let c := curveOfBranch (H) w
  (curveLocalSymbol q p c (mem_of_interiorPrime I hI x t) w.property.2 I x.val
    (outside_of_boundary I hI x) w.property.1).comp
    (stalkBranchEquiv x.val.val t.val).symm.toAddMonoidHom

theorem surfaceCharacters_unitOfPrime (x : Boundary I.val) (c : PointOne X)
    (hu : c.val ∈ U) (hs : c.val ⤳ x.val.val)
    (t : InteriorPrime (I.val.stalkIdeal x.val.val))
    (e : heightOnePrimeEquivCoheightOneGenerization x.val.val t.val =
      incident ((H) x.val) c hs) (a : K (X.residueField c.val) 1) :
    surfaceCharacters q p hd I hI x t ((incident ((H) x.val) c hs).unitOfPrime t.val e a) =
      curveLocalSymbol q p c hu (KatoSaito.Surface.coheight_curve hd c) I x.val
        (outside_of_boundary I hI x) hs a := by
  have he : curveOfBranch (H) (heightOnePrimeEquivCoheightOneGenerization x.val.val t.val) = c :=
    Subtype.ext (congrArg (fun v : Branch x.val.val => v.val) e)
  subst c
  let w : Branch x.val.val := heightOnePrimeEquivCoheightOneGenerization x.val.val t.val
  exact congrArg (curveLocalSymbol q p (curveOfBranch (H) w) hu w.property.2 I x.val
    (outside_of_boundary I hI x) hs) ((stalkBranchEquiv x.val.val t.val).symm_apply_apply a)

theorem hasSurfaceModulus_surfaceCharacters :
    HasSurfaceModulus I.val (surfaceCharacters q p hd I hI) := by
  intro x t b hb
  let w : Branch x.val.val := heightOnePrimeEquivCoheightOneGenerization x.val.val t.val
  let c := curveOfBranch (H) w
  have hu : c.val ∈ U := mem_of_interiorPrime I hI x t
  let a := (stalkBranchEquiv x.val.val t.val).symm b
  change curveLocalSymbol q p c hu w.property.2 I x.val
    (outside_of_boundary I hI x) w.property.1 a = 0
  apply curveLocalSymbol_eq_zero
  have hm : w.unitOfPrime t.val rfl a ∈ branchPrincipal (I.val.stalkIdeal x.val.val) t.val := by
    change stalkBranchEquiv x.val.val t.val a ∈ _
    unfold a
    rw [AddEquiv.apply_symm_apply]
    exact hb
  exact (show ∀ r (e : heightOnePrimeEquivCoheightOneGenerization x.val.val r = w),
    w.unitOfPrime r e a ∈ branchPrincipal (I.val.stalkIdeal x.val.val) r from by
      intro r e
      have h : r = t.val := (heightOnePrimeEquivCoheightOneGenerization x.val.val).injective e
      subst r
      exact hm) w.prime w.point_prime

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
