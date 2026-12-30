/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveBranchRelations

/-! # Independent boundary classes of one integral curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor RingMilnor.Surface Puncture MilnorSupport

attribute [local instance] isIntegral_integralComponentAt

variable {X : Scheme.{u}} {U : X.Opens}
    (c : PointOne X) (hu : c.val ∈ U) (hc : coheight c.val = 1) (I : Modulus U)

/-- The omitted closed points through which the curve passes. -/
abbrev CurveBoundary (U : X.Opens) (c : PointOne X) :=
  {x : closedPoints X // x.val ∉ U ∧ c.val ⤳ x.val}

local notation "Z" => integralComponentAt c.val
local notation "j" => Scheme.IdealSheafData.subschemeι (integralComponentAt c.val)

include hu in
theorem curveBoundary_finite [IsNoetherian X] : Finite (CurveBoundary U c) := by
  have : IsNoetherian (Z).subscheme := LocallyOfFiniteType.isNoetherian (j)
  let J := (boundaryPower U 0).val.comap (j)
  have hi : genericPoint (Z).subscheme ∉ J.support := by
    rw [show J = (boundaryPower U 0).val.comap (j) from rfl, Scheme.IdealSheafData.support_comap]
    change (j) (genericPoint (Z).subscheme) ∉ (boundaryPower U 0).val.support
    rw [show (j) (genericPoint (Z).subscheme) = c.val from genericPointOf_integralComponentAt c.val]
    exact (isModulus_iff U _).mp (boundaryPower U 0).property _ hu
  have hd := (height_genericPoint_integralComponent c.val).trans c.property
  have := boundary_finite hd J hi
  let z (x : CurveBoundary U c) : (Z).subscheme := ⟨x.val.val, x.property.2.mem_closure⟩
  have hz (x : CurveBoundary U c) : z x ∈ closedPoints (Z).subscheme := by
    apply mem_closedPoints_iff.mpr
    have he := (mem_closedPoints_iff.mp x.val.property).preimage (j).continuous
    have e : (j) ⁻¹' {(j) (z x)} = {z x} :=
      Set.ext fun _ => (j).isClosedEmbedding.injective.eq_iff
    exact e ▸ (show IsClosed ((j) ⁻¹' {(j) (z x)}) from he)
  have hm (x : CurveBoundary U c) : z x ∈ J.support := by
    rw [show J = (boundaryPower U 0).val.comap (j) from rfl, Scheme.IdealSheafData.support_comap]
    exact x.property.1
  refine Finite.of_injective (fun x => (⟨⟨z x, hz x⟩, hm x⟩ : Boundary J)) ?_
  intro x y he
  exact Subtype.ext (Subtype.ext (congrArg (fun a : Boundary J => (j) a.val.val) he))

/-- The subgroup cut out by the branch principal units at one omitted point. -/
def curveBranchUnits (x : CurveBoundary U c) :
    AddSubgroup (K (X.residueField c.val) 1) :=
  let t : Branch x.val.val := ⟨c.val, x.property.2, hc⟩
  (branchPrincipal (I.val.stalkIdeal x.val.val) t.prime).comap
    (t.unitOfPrime t.prime t.point_prime).toAddMonoidHom

/-- Tuple of congruence quotients, one for each omitted point. -/
abbrev CurveBoundaryTerms :=
  ∀ x : CurveBoundary U c, K (X.residueField c.val) 1 ⧸ curveBranchUnits c hc I x

/-- Simultaneous reduction of a rational function along the omitted points. -/
def curveBoundaryDiagonal : K (X.residueField c.val) 1 →+ CurveBoundaryTerms c hc I :=
  AddMonoidHom.pi fun x => QuotientAddGroup.mk' (curveBranchUnits c hc I x)

theorem curveBoundaryDiagonal_apply (a : K (X.residueField c.val) 1) (x : CurveBoundary U c) :
    curveBoundaryDiagonal c hc I a x = QuotientAddGroup.mk' (curveBranchUnits c hc I x) a :=
  rfl

theorem curveBoundaryDiagonal_mem_ker (a : K (X.residueField c.val) 1) :
    a ∈ (curveBoundaryDiagonal c hc I).ker ↔ ∀ x, a ∈ curveBranchUnits c hc I x := by
  rw [AddMonoidHom.mem_ker, funext_iff]
  exact forall_congr' fun _ => QuotientAddGroup.eq_zero_iff _

variable (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]

include q hu in
theorem curveBoundaryDiagonal_surjective : Function.Surjective (curveBoundaryDiagonal c hc I) := by
  classical
  intro a
  choose t ht using fun x : CurveBoundary U c => QuotientAddGroup.mk'_surjective _ (a x)
  let v : closedPoints X → K (X.residueField c.val) 1 := fun x =>
    if h : x.val ∉ U ∧ c.val ⤳ x.val then t ⟨x, h⟩ else 0
  obtain ⟨b, hb⟩ := exists_branch_approximation_outside q c hu hc I v
  refine ⟨b, funext fun x => ?_⟩
  have h : b - v x.val ∈ curveBranchUnits c hc I x :=
    hb x.val x.property.1 x.property.2
  rw [show v x.val = t x from dite_eq_left x.property] at h
  rw [curveBoundaryDiagonal_apply, ← ht x]
  exact QuotientAddGroup.eq_iff_sub_mem.mpr h

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
