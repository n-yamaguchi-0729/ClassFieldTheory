/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceFiniteValues
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceFiniteChart

/-! # Reading the surface character on a single branch -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

open Wiesend.Mixed MilnorSupport

variable {X : Scheme.{u}} {U : X.Opens} [IsIntegral X]
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (hd : topologicalKrullDim X = 2)
    [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (hU : IsRegular U.toScheme) (hX : IsRegular X)

local notation "e" => pointDegree q hd hU

open RingMilnor RingMilnor.Surface
open scoped DirectSum

attribute [local instance] Scheme.smallNisnevichGrothendieck IsNormal.stalk_normal

variable (I : Modulus U) (hI : I.val.support = U.compl)

local notation "M" => (modulusSystem q p)
local notation "H" => coheight_closedPoint q hd

open Puncture

/-- The local symbol at a branch of the arithmetic surface. -/
def branchSymbol (x : closedPoints X) (hx : x.val ∉ U)
    (t : Branch x.val) (ht : t.val ∈ U) :
    K (X.residueField t.val) 1 →+ (M).X (OrderDual.toDual I) :=
  curveLocalSymbol q p (curveOfBranch (H) t) ht t.property.2 I x hx t.property.1

omit [AlgebraicGeometry.IsNormal X] in
theorem branchEvaluation_putTerm (x : Boundary I.val) (t : Branch x.val.val)
    (ht : t.val ∉ I.val.support) (a : K (X.residueField t.val) 1) :
    branchEvaluation (I.val.stalkIdeal x.val.val) (surfaceCharacters q p hd I hI x)
        (Branch.putTerm I.val t ht a) =
      branchSymbol q p hd I x.val (outside_of_boundary I hI x) t
        (not_not.mp (fun h => ht ((surface_support_iff I hI _).mpr h))) a := by
  rw [Branch.putTerm, AddMonoidHom.comp_apply, branchEvaluation_putBranch]
  let c := curveOfBranch (H) t
  have hu : c.val ∈ U := not_not.mp (fun h => ht ((surface_support_iff I hI _).mpr h))
  exact surfaceCharacters_unitOfPrime q p hd I hI x c hu t.property.1
    ⟨t.prime, (t.mem_support_iff I.val).not.mp ht⟩ t.point_prime a

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [IsNormal Y] [JacobsonSpace Y]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f]
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : (f ⁻¹ᵁ U).toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]
    (hdY : topologicalKrullDim Y = 2)

local notation "L" => pullModulus f I
local notation "χ" => surfaceCharacters qY pY hdY (L) (pullModulus_support f I hI)
local notation "P" => modulusPush q p f qY pY I

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNormal X]
    [AlgebraicGeometry.IsNormal Y] [IsDominant f] in
theorem finiteEvaluation_putTerm (w : Boundary (L).val) (t : Branch w.val.val)
    (ht : t.val ∉ (L).val.support) (a : K (Y.residueField t.val) 1)
    (hw : w.val.val ∉ f ⁻¹ᵁ U) (hu : t.val ∈ f ⁻¹ᵁ U) :
    finiteEvaluation q p I hI f qY pY hdY w (Branch.putTerm (L).val t ht a) =
      (P) (branchSymbol qY pY hdY (L) w.val hw t hu a) := by
  rw [finiteEvaluation, AddMonoidHom.comp_apply, branchEvaluation_putTerm]

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
