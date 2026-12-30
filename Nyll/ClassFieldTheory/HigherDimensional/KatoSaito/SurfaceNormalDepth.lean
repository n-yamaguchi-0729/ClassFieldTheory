/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceTerm
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.BoundaryPower
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNormalPrecision
public import Nyll.SchemeTheory.Divisors.PointIdealStalk

/-! # Admissible functions at singular points of a normal surface

Only finitely many omitted points lie on a fixed curve through the open.
A power of the reduced boundary ideal ensures that its principal units
have trivial differential at all those points simultaneously. -/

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


attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable (I : Modulus U)

open MilnorSupport
open scoped DirectSum

local notation "F" => relativeMilnor I.val 2

local notation "δ" => coniveauDifferential F 1

open RingMilnor.Surface

variable (c : PointOne X) (hc : c.val ∈ U)

open IsLocalRing
attribute [local instance] IsNormal.stalk_normal

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNormal X] [JacobsonSpace X] in
include hc in
theorem finite_omitted_on_curve :
    {z : closedPoints X | z.val ∉ U ∧ c.val ⤳ z.val}.Finite := by
  have h (x : X) (hx : x ∉ U ⊔ awayPoint c.val) : IsClosed ({x} : Set X) := by
    have hs : c.val ⤳ x := by
      by_contra ht
      exact hx (Or.inr ((mem_awayPoint _ _).mpr ht))
    exact isClosed_of_strict_specialization c.property.le hs (fun e => hx (Or.inl (e ▸ hc)))
  obtain ⟨s, hs⟩ := exists_punctured _ h
  apply s.finite_toSet.subset
  intro z hz
  by_contra hm
  have hu := (closedPoint_mem_punctured s z).mpr hm
  rw [hs] at hu
  exact hu.elim hz.1 (fun he => (mem_awayPoint _ _).mp he hz.2)

omit [JacobsonSpace X] in
include p in
theorem exists_differential_local_depth (z : closedPoints X) (hs : c.val ⤳ z.val) :
    ∃ n : ℕ, ∀ a : K (X.residueField c.val) 1,
      (let t : Puncture.Branch z.val := ⟨c.val, hs, coheight_curve hd c⟩
       t.unitOfPrime t.prime t.point_prime a ∈
        branchPrincipal (maximalIdeal (X.presheaf.stalk z.val) ^ n) t.prime) →
      δ (curveTerm hd I c hc a) z = 0 := by
  let t : Puncture.Branch z.val := ⟨c.val, hs, coheight_curve hd c⟩
  have hp := (isModulus_iff U _).mp I.property _ hc
  let v : InteriorPrime (I.val.stalkIdeal z.val) :=
    ⟨t.prime, (t.mem_support_iff I.val).not.mp hp⟩
  have hi : genericPoint X ∉ I.val.support :=
    (isModulus_iff U _).mp I.property _ ((genericPoint_specializes c.val).mem_open U.isOpen hc)
  have hz := coheight_closedPoint p hd z
  obtain ⟨n, -, hn⟩ := exists_relation_depth (I.val.stalkIdeal z.val)
    (Puncture.dim_two_iff.mpr hz) (fun _ : Unit => v)
  refine ⟨n, fun a ha => ?_⟩
  rw [differential_curveTerm p hd I c hc z hs]
  exact AddMonoidHom.mem_ker.mp (Puncture.interiorPoint_relations hz I.val hi (hn () _ ha))

omit [JacobsonSpace X] in
include p in
/-- The power depends on the curve and the original modulus, but not on
the rational function or the omitted point of the curve. -/
theorem exists_differential_depth :
    ∃ J : Modulus U, J.val.support = U.compl ∧
      ∀ (z : closedPoints X), z.val ∉ U → ∀ (hs : c.val ⤳ z.val) (a : K (X.residueField c.val) 1),
        (let t : Puncture.Branch z.val := ⟨c.val, hs, coheight_curve hd c⟩
         t.unitOfPrime t.prime t.point_prime a ∈ branchPrincipal (J.val.stalkIdeal z.val) t.prime) →
        δ (curveTerm hd I c hc a) z = 0 := by
  classical
  let S := {z : closedPoints X | z.val ∉ U ∧ c.val ⤳ z.val}
  let := (finite_omitted_on_curve c hc).fintype
  choose n hn using fun z : S => exists_differential_local_depth p hd I c hc z.val z.property.2
  let N := Finset.univ.sup n
  refine ⟨boundaryPower U N, rfl, fun z hz hs a ha => ?_⟩
  let i : S := ⟨z, hz, hs⟩
  have hl : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
  apply hn i a
  let D := Scheme.IdealSheafData.vanishingIdeal U.compl
  have hm : D.stalkIdeal z.val ≤ maximalIdeal _ :=
    le_maximalIdeal (stalkIdeal_ne_top_of_mem D z.val hz)
  refine DVR.principal_mono _ (Ideal.map_mono ?_) ha
  change (D ^ (N + 1)).stalkIdeal z.val ≤ maximalIdeal _ ^ n i
  rw [Scheme.IdealSheafData.stalkIdeal_pow]
  exact (Ideal.pow_le_pow_right (hl.trans N.le_succ)).trans (pow_le_pow_left hm _)

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
