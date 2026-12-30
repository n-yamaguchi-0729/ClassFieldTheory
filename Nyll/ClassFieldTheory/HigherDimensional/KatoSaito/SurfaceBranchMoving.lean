/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceApproximation
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNormalPoint

/-! # Generation of the omitted point groups by interior curves -/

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

local notation "J" => I.val.stalkIdeal z.val
local notation "δz" => Puncture.interiorPoint (coheight_closedPoint p hd z) I.val

variable [IsSeparated p] [QuasiCompact p]

omit [JacobsonSpace X]

theorem putBranch_mem_movable (hz : z.val ∉ U) (t : Puncture.Branch z.val)
    (ht : t.val ∈ U) (a : Additive (Kappa t.prime)ˣ) :
    let h := (isModulus_iff U _).mp I.property _ ht
    δz (putBranch (J) ⟨t.prime, (t.mem_support_iff I.val).not.mp h⟩ a) ∈ movable I z := by
  intro h
  let c := Puncture.curveOfBranch (coheight_closedPoint p hd) t
  let E := t.unitOfPrime t.prime t.point_prime
  have he := differential_mem_movable p hd I z hz c ht t.property.1 (E.symm a)
  rw [differential_curveTerm p hd I c ht z t.property.1 (E.symm a)] at he
  change δz (putBranch (J) ⟨t.prime, (t.mem_support_iff I.val).not.mp h⟩
    (E (E.symm a))) ∈ movable I z at he
  rwa [AddEquiv.apply_symm_apply] at he

theorem interiorPrime_mem_movable (hz : z.val ∉ U) (t : InteriorPrime (J))
    (ht : pointOfHeightOnePrime t.val ∈ U) (a : Additive (Kappa t.val)ˣ) :
    δz (putBranch (J) t a) ∈ movable I z := by
  obtain ⟨t, ht'⟩ := t
  let r : Puncture.Branch z.val := heightOnePrimeEquivCoheightOneGenerization z.val t
  have he : t = r.prime :=
    ((heightOnePrimeEquivCoheightOneGenerization z.val).symm_apply_apply t).symm
  have hr : r.val ∈ U := ht
  generalize r = s at he hr
  subst t
  exact putBranch_mem_movable p hd I z hz s hr a

include p hd in
/-- The local contribution at an omitted point can be moved independently,
even when the current ideal omits some of the boundary curves. -/
theorem mem_movable (hu : genericPoint X ∈ U) (hz : z.val ∉ U)
    (a : PointH F z.val 2) : a ∈ movable I z := by
  classical
  have hi := (isModulus_iff U _).mp I.property _ hu
  obtain ⟨M, _, hM⟩ := exists_fullSupport_le I
  have hm := (isModulus_iff U _).mp M.property _ hu
  let S := {t : InteriorPrime (J) | pointOfHeightOnePrime t.val ∉ U}
  have hS : S.Finite := by
    have hf := boundaryPrimes_finite (M.val.stalkIdeal z.val)
      (stalkIdeal_ne_bot_of_generic M.val hm z.val)
    refine (hf.preimage (Set.injOn_of_injective
      (Subtype.val_injective (p := fun t => ¬ (J) ≤ t.val.asIdeal)))).subset ?_
    intro t ht
    exact (Puncture.mem_support_iff M.val z.val t.val).mp (by rw [hM]; exact ht)
  obtain ⟨b, hb, rfl⟩ :=
    Puncture.exists_interiorPoint_avoiding_of_normal (coheight_closedPoint p hd z) I.val hi hS a
  rw [← DirectSum.sum_support_of b, map_sum]
  apply AddSubgroup.sum_mem
  intro t _
  by_cases ht : pointOfHeightOnePrime t.val ∈ U
  · rw [← putBranch_eq_of]
    exact interiorPrime_mem_movable p hd I z hz t ht _
  rw [hb t ht, map_zero, map_zero]
  exact (movable I z).zero_mem

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
