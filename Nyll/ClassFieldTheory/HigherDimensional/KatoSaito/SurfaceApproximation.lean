/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceTerm
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceCurveRelations
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveBranchApproximation

/-! # Moving a single boundary contribution by an interior rational function -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

variable {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    (hd : topologicalKrullDim X = 2)

open CategoryTheory.Limits RingMilnor

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    {U : X.Opens} (hU : IsRegular U.toScheme)

local notation "A" => absolute (symbolsFunctor 2) X

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable (I : Modulus U)

open MilnorSupport
open scoped DirectSum

local notation "F" => relativeMilnor I.val 2
local notation "ι" => kernel.ι (reduce (symbolsFunctor 2) I.val)
local notation "e" => pointDegree p hd hU
local notation "Z" c:max => Scheme.IdealSheafData.subscheme (integralComponentAt (Subtype.val c))

local notation "B" => ⨁ c : PointOne X, PointH F c.val 1
local notation "δ" => coniveauDifferential F 1

open RingMilnor.Surface

variable (z : closedPoints X)

attribute [local instance] IsNormal.stalk_normal

omit [JacobsonSpace X]

/-- Local terms which can be realized without changing the other omitted points. -/
def movable : AddSubgroup (PointH F z.val 2) where
  carrier := {a | ∃ b : B, δ b z = a ∧
    ∀ y : closedPoints X, y ≠ z → y.val ∉ U → δ b y = 0}
  zero_mem' := by
    refine ⟨0, ?_, fun y _ _ => ?_⟩ <;> rw [map_zero, DFinsupp.zero_apply]
  add_mem' := by
    rintro _ _ ⟨b, hb, hb'⟩ ⟨b', hc, hc'⟩
    refine ⟨b + b', ?_, fun y hy hu => ?_⟩
    · rw [map_add, DFinsupp.add_apply, hb, hc]
    · rw [map_add, DFinsupp.add_apply, hb' y hy hu, hc' y hy hu, zero_add]
  neg_mem' := by
    rintro _ ⟨b, hb, hb'⟩
    refine ⟨-b, ?_, fun y hy hu => ?_⟩
    · rw [map_neg, DFinsupp.neg_apply, hb]
    · rw [map_neg, DFinsupp.neg_apply, hb' y hy hu, neg_zero]

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNormal X] in
theorem branchPrincipal_le {J : Modulus U} (h : J ≤ I)
    (t : HeightOnePrime (X.presheaf.stalk z.val)) :
    branchPrincipal (J.val.stalkIdeal z.val) t ≤ branchPrincipal (I.val.stalkIdeal z.val) t :=
  fun _ ha => DVR.principal_mono (Kappa t) (Ideal.map_mono
    ((Scheme.IdealSheafData.le_iff_stalkIdeal_le.mp (show J.val ≤ I.val from h)) z.val)) ha

variable [IsSeparated p] [QuasiCompact p]

include p in
/-- Weak approximation on a curve realizes one prescribed local term while
leaving every other boundary coordinate zero. -/
theorem differential_mem_movable (hz : z.val ∉ U)
    (c : PointOne X) (hc : c.val ∈ U) (hs : c.val ⤳ z.val)
    (a : K (X.residueField c.val) 1) :
    δ (curveTerm hd I c hc a) z ∈ movable I z := by
  obtain ⟨J, he, hJ⟩ := exists_differential_depth p hd I c hc
  obtain ⟨b, hb, ho⟩ := Wiesend.Mixed.exists_branch_approximation_at p c hc
    (coheight_curve hd c) J z (by rw [he]; exact hz) hs a
  refine ⟨curveTerm hd I c hc b, ?_, fun y hy hu => ?_⟩
  · have h := hJ z hz hs (b - a) hb
    rwa [map_sub, map_sub, DFinsupp.sub_apply, sub_eq_zero] at h
  by_cases h : c.val ⤳ y.val
  · exact hJ y hu h b (ho y hy (by rw [he]; exact hu) h)
  exact differential_curveTerm_nonincident hd I c hc y h b

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
