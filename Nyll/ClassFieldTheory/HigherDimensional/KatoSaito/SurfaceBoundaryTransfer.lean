/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceFiniteChart
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.BranchSymbolSum

/-! # Descent of branch evaluations through finite pointed neighbourhoods -/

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

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [IsNormal Y] [JacobsonSpace Y]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f]
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : (f ⁻¹ᵁ U).toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]
    (hdY : topologicalKrullDim Y = 2)

local notation "L" => pullModulus f I
local notation "χ" => surfaceCharacters qY pY hdY (L) (pullModulus_support f I hI)
local notation "P" => modulusPush q p f qY pY I

open Puncture

local notation "E" => finiteEvaluation q p I hI f qY pY hdY

omit [AlgebraicGeometry.IsNormal X] [AlgebraicGeometry.IsNormal Y] [IsDominant f] in
/-- Pulling back a term along all the branches above a fixed point and
then evaluating downstairs is the same as evaluating the term itself. -/
theorem finiteEvaluation_pull (w : Boundary (L).val) (x : Boundary I.val)
    (h : f w.val.val = x.val.val) (het : EtaleAt f w.val.val)
    (hres : IsIso (f.residueFieldMap w.val.val)) (r : Branch x.val.val)
    (hr : r.val ∉ I.val.support) (a : K (X.residueField r.val) 1) :
    (∑ᶠ t : {t : Branch w.val.val // f t.val = r.val},
      (E) w (Branch.putTerm (I.val.comap f) t.val
        (Branch.notMem_over f I.val hr t.val t.property)
        (Branch.pullResidue f t.val t.property a))) =
    branchEvaluation (I.val.stalkIdeal x.val.val) (surfaceCharacters q p hd I hI x)
      (Branch.putTerm I.val r hr a) := by
  have hu : r.val ∈ U := not_not.mp fun hn => hr ((surface_support_iff I hI _).mpr hn)
  have hw := outside_of_boundary (L) (pullModulus_support f I hI) w
  rw [finsum_finiteEvaluation q p I hI f qY pY hdY w hr a hw hu,
    branchEvaluation_putTerm q p hd I hI x r hr a]
  exact finsum_branchSymbol_push q p hd I f qY pY hdY w.val x.val h het hres
    (outside_of_boundary I hI x) r hu
    (fun t => show f t.val.val ∈ U from t.property.symm ▸ hu) a

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
