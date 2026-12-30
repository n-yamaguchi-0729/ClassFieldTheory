/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Curves.ChowPicard
public import Nyll.AlgebraicCurves.Models.ConstantExtension.PicardDescent
public import Nyll.AlgebraicCurves.Models.ConstantExtension.ModelConstants
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictEqMem
public import Nyll.AlgebraicCurves.Places.ConstantExtension.RamificationIndexForgetConstantsEqOneAdjoinRangeEqTop
public import Nyll.SchemeTheory.Morphisms.SmoothCurve
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Constant field extension on the Chow group of a smooth proper curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve EtaleFundamentalGroups.Inertia

namespace HigherDimensionalClassFieldTheory.Curves

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (c : X ⟶ Spec (.of k))
    [IsCurve k c] [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

omit [Finite k] [IsProper c] in
/-- The smooth proper curve remains a curve after extending the constants. -/
theorem isCurve_constantExtension (L : Type u) [Field L] [Algebra k L] :
    IsCurve L (Limits.pullback.snd c (ξ k L)) := by
  have : IsIntegral (Limits.pullback c (ξ k L)) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback c (ξ k L))
  exact SmoothOfRelativeDimension.isCurve _

/-- Geometric integrality gives the full constants in the actual function field. -/
theorem constantsAreBase_of_geometricallyIntegral :
    let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
    ConstantsAreBase k X.functionField := by
  intro base
  let L := AlgebraicClosure k
  let r := Limits.pullback.snd c (ξ k L)
  have : IsCurve L r := isCurve_constantExtension c L
  let _ : Algebra L (Limits.pullback c (ξ k L)).functionField :=
    (baseToFunctionField r).toAlgebra
  have : IsCurveOver L (Limits.pullback c (ξ k L)).functionField :=
    (literalCurveModel_functionField_properties r).1
  exact (literalCurveModel c).constantsAreBase_of_constantModel
    (literalCurveModel r) (Iso.refl _) (Category.id_comp r)

variable (K : Type u) [Field K] [Finite K] [Algebra k K]

local notation "Y" => Limits.pullback c (ξ k K)
local notation "q" => Limits.pullback.snd c (ξ k K)
local notation "p" => Limits.pullback.fst c (ξ k K)
local notation "F" => X.functionField
local notation "E" => Scheme.functionField Y

/-- Extension of constants on the full Chow group, via the original function fields. -/
def constantChowPullback : ChowZero c →+ ChowZero q := by
  have : Module.Finite k K := .of_finite
  have : IsCurve K q := isCurve_constantExtension c K
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ : Algebra K E := (baseToFunctionField q).toAlgebra
  have : IsCurveOver K E := (literalCurveModel_functionField_properties q).1
  let M := literalCurveModel c
  let N := literalCurveModel q
  let e := M.constantPicardBaseChange N (Iso.refl _) (Category.id_comp q)
  exact (picEquivChow q).toAddMonoidHom.comp (e.comp (picEquivChow c).symm.toAddMonoidHom)

/-- No divisor class becomes principal after a finite extension of constants. -/
theorem constantChowPullback_injective :
    Function.Injective (constantChowPullback c K) := by
  have : Module.Finite k K := .of_finite
  have : IsCurve K q := isCurve_constantExtension c K
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ : Algebra K E := (baseToFunctionField q).toAlgebra
  have : IsCurveOver K E := (literalCurveModel_functionField_properties q).1
  let M := literalCurveModel c
  let N := literalCurveModel q
  have hi := M.constantPicardBaseChange_injective N (Iso.refl _) (Category.id_comp q)
    (constantsAreBase_of_geometricallyIntegral c)
  exact (picEquivChow q).injective.comp (hi.comp (picEquivChow c).symm.injective)

omit [Finite k] [GeometricallyIntegral c] in
/-- In the divisor description, a closed point retains its original coefficient. -/
theorem divisorEquiv_apply_closedPointPlace (a : ZeroCycle X) (x : closedPoints X) :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    divisorEquiv c a (closedPointPlace c x) = a x := by
  intro alg
  change divisorEquiv c a (closedPointPlaceEquiv c x) = _
  rw [divisorEquiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]

/-- Pullback of a zero-cycle has the original coefficient at every point above
its support. The multiplicity is one because the constants are separable. -/
theorem constantChowPullback_classOf (a : ZeroCycle X) (b : ZeroCycle Y) :
    let := LocallyOfFiniteType.jacobsonSpace c
    let _ : Module.Finite k K := .of_finite
    (∀ y, b y = a ((p).onClosedPoints y)) →
      constantChowPullback c K (ChowZero.classOf c a) = ChowZero.classOf q b := by
  intro hX hK hb
  have : IsCurve K q := isCurve_constantExtension c K
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ : Algebra K E := (baseToFunctionField q).toAlgebra
  have : IsCurveOver K E := (literalCurveModel_functionField_properties q).1
  let M := literalCurveModel c
  let N := literalCurveModel q
  let _ : Algebra F E := M.constantModelAlgebra N (Iso.refl _)
  let _ : Algebra k E := ((algebraMap K E).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k F E := M.constantModel_isScalarTower N (Iso.refl _) (Category.id_comp q)
  obtain ⟨hInt, hgen⟩ := M.constantModel_isIntegral_and_adjoin N (Iso.refl _) (Category.id_comp q)
  have hr (y : closedPoints ↥(Y : Scheme.{u})) :
      (closedPointPlace q y).restrictConstants F (K := k) =
      closedPointPlace c ((p).onClosedPoints y) := by
    change ((closedPointPlace q y).forgetConstants (K := k)).restrict F = _
    apply Place.restrict_eq_of_forall_mem
    intro z hz
    change z ∈ (closedPointPlace c ((p).onClosedPoints y)).toValuationSubring.toSubring at hz
    rw [← closedPointPlace_range c] at hz
    obtain ⟨s, rfl⟩ := hz
    change algebraMap F E (algebraMap _ F s) ∈
      (closedPointPlace q y).toValuationSubring.toSubring
    rw [← closedPointPlace_range q]
    exact ⟨_, (N.constantBaseEmbedding_stalk c (Iso.refl _) y.val s).symm⟩
  have hd : Divisor.pullbackConstants K E (divisorEquiv c a) = divisorEquiv q b := by
    apply Finsupp.ext
    intro w
    obtain ⟨y, rfl⟩ := closedPointPlace_surjective q w
    rw [Divisor.pullbackConstants_apply,
      Place.ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top hgen,
      Nat.cast_one, one_mul, hr, divisorEquiv_apply_closedPointPlace,
      divisorEquiv_apply_closedPointPlace, hb]
  rw [← picToChow_mk c a, ← picToChow_mk q b]
  change (picEquivChow q) (Pic.baseChange k K F E ((picEquivChow c).symm
    ((picEquivChow c) (H1Gm.mk (divisorEquiv c a))))) =
    (picEquivChow q) (H1Gm.mk (divisorEquiv q b))
  rw [AddEquiv.symm_apply_apply]
  apply congrArg (picEquivChow q)
  change H1Gm.mk (Divisor.pullbackConstants K E (divisorEquiv c a)) = _
  rw [hd]

end HigherDimensionalClassFieldTheory.Curves
