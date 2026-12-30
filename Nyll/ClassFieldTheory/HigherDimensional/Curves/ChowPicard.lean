/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Curves.Injectivity
public import Nyll.SchemeTheory.Cycles.Zero.ChowDegree
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardDegree

/-! # The full Picard group as the Chow group of a smooth proper curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry Stacks.Chow
open AlgebraicCurve EtaleFundamentalGroups.Inertia

namespace HigherDimensionalClassFieldTheory.Curves

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (c : X ⟶ Spec (.of k))
    [IsCurve k c] [IsProper c] [SmoothOfRelativeDimension 1 c]

local notation "F" => X.functionField

/-- Write a divisor in closed-point coordinates and take its Chow class. -/
def picToChow :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    Pic k F →+ ChowZero c := by
  intro base
  refine QuotientAddGroup.lift Divisor.principal
    ((ChowZero.classOf c).comp (divisorEquiv c).symm.toAddMonoidHom) ?_
  intro D hD
  apply classOf_eq_zero_of_principal c ((divisorEquiv c).symm D)
  rw [AddEquiv.apply_symm_apply]
  exact hD

omit [Finite k] in
/-- The comparison is the identity in closed-point coordinates. -/
theorem picToChow_mk (a : ZeroCycle X) :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    picToChow c (H1Gm.mk (divisorEquiv c a)) = ChowZero.classOf c a := by
  intro base
  exact congrArg (ChowZero.classOf c) ((divisorEquiv c).symm_apply_apply a)

/-- The divisor class group and the zero-cycle Chow group agree on a
smooth proper curve, including the degree part. -/
def picEquivChow :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    Pic k F ≃+ ChowZero c := by
  intro base
  refine AddEquiv.ofBijective (picToChow c) ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero (picToChow c)).mpr
    intro x
    obtain ⟨D, rfl⟩ := H1Gm.mk_surjective x
    obtain ⟨a, rfl⟩ := (divisorEquiv c).surjective D
    rw [picToChow_mk]
    intro h
    exact (QuotientAddGroup.eq_zero_iff _).mpr ((classOf_eq_zero_iff c a).mp h)
  · intro x
    obtain ⟨a, rfl⟩ := ChowZero.classOf_surjective c x
    exact ⟨_, picToChow_mk c a⟩

/-- This identification preserves degrees over the given finite field. -/
theorem degree_picEquivChow :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    ∀ [HasPrincipalDivisors k F] (x : Pic k F),
      ChowZero.degree c (picEquivChow c x) = H1Gm.degree k F x := by
  intro base principal x
  obtain ⟨D, rfl⟩ := H1Gm.mk_surjective x
  obtain ⟨a, rfl⟩ := (divisorEquiv c).surjective D
  change ChowZero.degree c (picToChow c (H1Gm.mk (divisorEquiv c a))) = _
  rw [picToChow_mk, ChowZero.degree_classOf, H1Gm.degree_mk, degree_divisorEquiv]

end HigherDimensionalClassFieldTheory.Curves
