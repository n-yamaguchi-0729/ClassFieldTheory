/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceCommon
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersSum
public import Nyll.SchemeTheory.Nisnevich.PunctureLocalEvaluation

/-! # Detecting the surface cycle kernel by étale descent at the boundary -/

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

local notation "N" => relativeMilnor I.val 2
local notation "ι" => Limits.kernel.ι (reduce (symbolsFunctor 2) I.val)
local notation "B" => ⨁ c : PointOne X, PointH (N) c.val 1
local notation "δ" => coniveauDifferential (N) 1
local notation "χ" => surfaceCharacters q p hd I hI
local notation "Q" => modulusFamily q p
local notation "H" => coheight_closedPoint q hd

theorem surfacePrincipalCycle_curveSumMap (b : B) :
    surfacePrincipalCycle hd (curveSumMap ι 1 b) = relativeDivisor hd I b := by
  classical
  induction b using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | of c b =>
    rw [curveSumMap_of, surfacePrincipalCycle_of, relativeDivisor_of]
    rfl

/-- The evaluation on each boundary stalk should extend across pointed
étale neighbourhoods. The extensions take values in the same cycle quotient. -/
def BoundaryDescent : Prop :=
  ∀ x : Boundary I.val, Puncture.HasChartExtensions ((H) x.val) I.val
    (branchEvaluation (I.val.stalkIdeal x.val.val) ((χ) x))

variable (hi : genericPoint X ∉ I.val.support) (hD : BoundaryDescent q p hd I hI)

include hi hD in
theorem boundaryEvaluation_zero (b : B) (hb : ∀ c, c.val ∈ I.val.support → b c = 0)
    (hz : ∀ z : closedPoints X, z.val ∉ U → δ b z = 0) (x : Boundary I.val) :
    surfaceBoundaryEvaluation q p hd I hI x (curveSumMap ι 1 b) = 0 :=
  Puncture.evaluation_eq_zero (H) x.val I.val hi _ (hD x) b hb
    (hz x.val (outside_of_boundary I hI x))

include hi hD in
theorem restricted_relativeDivisor_mem (b : B) (hb : ∀ c, c.val ∈ I.val.support → b c = 0)
    (hz : ∀ z : closedPoints X, z.val ∉ U → δ b z = 0) :
    restrictCycle U (relativeDivisor hd I b) ∈ modulusRelations q p I := by
  have h := finsum_surfaceBoundaryEvaluation q p hd I hI (curveSumMap ι 1 b)
  simp only [boundaryEvaluation_zero q p hd I hI hi hD b hb hz, finsum_zero,
    surfacePrincipalCycle_curveSumMap, eq_neg_iff_add_eq_zero, zero_add] at h
  exact (modulusFamily_ker q p (OrderDual.toDual I)).le (AddMonoidHom.mem_ker.mpr h)

include hi hD in
/-- Remove the boundary curves from a coniveau relation and evaluate its
remaining local terms. Only the open is required to be regular. -/
theorem interiorCycle_ker_le_of_descent :
    (interiorCycle e I).ker ≤ modulusRelations q p I := by
  have : X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from q]; infer_instance⟩
  intro a ha
  obtain ⟨b, hb, he⟩ :=
    (mem_interiorCycle_ker_iff (n := 1) hd.le e I a).mp ha
  obtain ⟨d, hd', hdv⟩ := Puncture.exists_interior_curves (n := 1) (H) I.val hi b
  have eq : restrictCycle U (relativeDivisor hd I d) = a := by
    ext x
    rw [← interiorCoordinate_relativeDivisor q hd hU I d x, hdv]
    exact he x
  rw [← eq]
  exact restricted_relativeDivisor_mem q p hd I hI hi hD d hd' (by rw [hdv]; exact hb)

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
