/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Curves.ChowPicard
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.ClassGroup.ConstantExtension

/-! # Finiteness of the degree-zero Chow group of a proper smooth curve -/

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

/-- On the degree-zero part the divisor comparison gives the actual
degree-zero Picard group. -/
def picZeroEquivChow :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    Pic0 k F ≃+ (ChowZero.degree c).ker := by
  intro base
  have : IsCurveOver k F := (literalCurveModel_functionField_properties c).1
  let e := picEquivChow c
  refine (H1Gm.ofPic0Equiv k F).trans (AddEquiv.ofBijective
    ((e.toAddMonoidHom.comp (H1Gm.degree k F).ker.subtype).codRestrict
      (ChowZero.degree c).ker ?_) ?_)
  · intro a
    exact (degree_picEquivChow c a.val).trans a.property
  · constructor
    · intro a b hab
      exact Subtype.ext (e.injective (congrArg Subtype.val hab))
    · intro a
      have h : H1Gm.degree k F (e.symm a.val) = 0 := by
        rw [← degree_picEquivChow c]
        exact (congrArg (ChowZero.degree c) (e.apply_symm_apply a.val)).trans a.property
      exact ⟨⟨_, h⟩, Subtype.ext (e.apply_symm_apply a.val)⟩

/-- The kernel of degree is finite, without a geometrically integral hypothesis. -/
theorem finite_degreeZero : Finite (ChowZero.degree c).ker := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  obtain ⟨hc, he⟩ := literalCurveModel_functionField_properties c
  obtain ⟨alg, ht, hF⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  have : Finite (Pic0 k F) := FunctionField.finite_pic0 k F
  exact Finite.of_equiv _ (picZeroEquivChow c).toEquiv

end HigherDimensionalClassFieldTheory.Curves
