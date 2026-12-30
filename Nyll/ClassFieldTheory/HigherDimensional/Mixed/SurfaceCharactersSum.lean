/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersCycle

/-! # The global sum formula on an arithmetic surface

On a curve, summing all the local characters gives the negative of the
interior principal cycle. For the diagonal of a Milnor class these cycles
cancel by the coniveau differential squared. -/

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

local notation "E" => surfaceBoundaryEvaluation q p hd I hI
local notation "i" => DirectSum.of (fun r : PointOne X => PointH F r.val 1)

/-- Include the omitted points of a curve into the boundary of the surface. -/
def curveBoundaryInSurface (c : PointOne X) (x : CurveBoundary U c) : Boundary I.val :=
  ⟨x.val, (surface_support_iff I hI _).mpr x.property.1⟩

variable (c : PointOne X)

open Classical in
theorem surfaceBoundaryEvaluation_support_of (a : PointH (F) c.val 1) :
    Function.support (fun x => (E) x ((i) c a)) ⊆ Set.range (curveBoundaryInSurface I hI c) := by
  intro x hx
  have hs : c.val ⤳ x.val.val := by
    by_contra h
    exact hx (surfaceBoundaryEvaluation_nonincident q p hd I hI x c h a)
  exact ⟨⟨x.val, outside_of_boundary I hI x, hs⟩, rfl⟩

theorem surfaceBoundaryEvaluation_finite (a : C) :
    Function.HasFiniteSupport (fun x => (E) x a) := by
  classical
  induction a using DirectSum.induction_on with
  | zero =>
    exact Set.finite_empty.subset fun x hx => (hx (map_zero ((E) x))).elim
  | of c a =>
    by_cases hu : c.val ∈ U
    · have := curveBoundary_finite c hu
      exact (Set.finite_range (curveBoundaryInSurface I hI c)).subset
        (surfaceBoundaryEvaluation_support_of q p hd I hI c a)
    exact Set.finite_empty.subset fun x hx =>
      (hx (surfaceBoundaryEvaluation_outside q p hd I hI x c hu a)).elim
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb

open Classical in
theorem finsum_surfaceBoundaryEvaluation_of (a : PointH (F) c.val 1) :
    (∑ᶠ x, (E) x ((i) c a)) =
      -((Q).map (OrderDual.toDual I)
        (restrictCycle U (curvePrincipalCycle c (KatoSaito.Surface.absoluteFunction hd c a)))) := by
  by_cases hu : c.val ∈ U
  · let g := curveBoundaryInSurface I hI c
    have hg : Function.Injective g := fun x y e =>
      Subtype.ext (congrArg (fun z : Boundary I.val => z.val) e)
    let f := fun x => (E) x ((i) c a)
    let := isDiscreteValuationRing_stalk_of_coheight_eq_one
      (KatoSaito.Surface.coheight_curve hd c)
    calc
      (∑ᶠ x, f x) = ∑ᶠ x ∈ Set.range g, f x := by
        rw [← finsum_mem_univ f]
        exact finsum_mem_inter_support_eq' f _ _ fun x hx =>
          iff_of_true (Set.mem_univ _) (surfaceBoundaryEvaluation_support_of q p hd I hI c a hx)
      _ = ∑ᶠ x, f (g x) := finsum_mem_range hg
      _ = ∑ᶠ z : CurveBoundary U c, curveLocalSymbol q p c hu
            (KatoSaito.Surface.coheight_curve hd c) I z.val z.property.1 z.property.2
            (codimOneResidueEquiv c.val 1 a) := by
        refine finsum_congr fun z => ?_
        exact surfaceBoundaryEvaluation_interior q p hd I hI (g z) c z.property.2 hu a
      _ = _ := finsum_curveLocalSymbol q p c hu (KatoSaito.Surface.coheight_curve hd c) I _
  simp only [surfaceBoundaryEvaluation_outside q p hd I hI _ c hu a, finsum_zero,
    restrict_surfacePrincipalCycle_outside hd c hu a, map_zero, neg_zero]

theorem finsum_surfaceBoundaryEvaluation (a : C) :
    (∑ᶠ x, (E) x a) =
      -((Q).map (OrderDual.toDual I) (restrictCycle U (surfacePrincipalCycle hd a))) := by
  classical
  induction a using DirectSum.induction_on with
  | zero => simp only [map_zero, finsum_zero, neg_zero]
  | of c b =>
    rw [surfacePrincipalCycle_of]
    exact finsum_surfaceBoundaryEvaluation_of q p hd I hI c b
  | add a b ha hb =>
    simp only [map_add]
    rw [finsum_add_distrib (surfaceBoundaryEvaluation_finite q p hd I hI a)
      (surfaceBoundaryEvaluation_finite q p hd I hI b), ha, hb, neg_add]

theorem surfaceCharacter_finite (a : K X.functionField 2) :
    Function.HasFiniteSupport (fun x => surfaceCharacter I.val (χ) x a) := by
  simp only [← surfaceBoundaryEvaluation_diagonal]
  exact surfaceBoundaryEvaluation_finite q p hd I hI _

theorem finsum_surfaceCharacter (a : K X.functionField 2) :
    (∑ᶠ x, surfaceCharacter I.val (χ) x a) = 0 := by
  simp only [← surfaceBoundaryEvaluation_diagonal]
  rw [finsum_surfaceBoundaryEvaluation, surfacePrincipalCycle_diagonal q hd,
    map_zero, map_zero, neg_zero]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
