/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Places.Ramification.RationalParameter
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FunctionField
public import Nyll.AlgebraicCurves.Models.Ramification.RamificationIndexPointPlaceEqOne
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality
public import Nyll.SchemeTheory.FunctionFields.StructureMorphismNaturality

/-! # Degree one for connected étale covers of a proper rational curve -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open TopologicalSpace AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {k : Type u} [Field k] [IsAlgClosed k] (M : CurveModel k (RatFunc k))

/-- A connected finite étale cover of a proper rational curve over an
algebraically closed field has degree one in every characteristic. -/
theorem finrank_finiteEtale_rational [IsNormalIntegral M.C]
    (V : FiniteEtale M.C) [IsConnected V] :
    let : IsIntegral V.left := isIntegral_left_of_isConnected_finiteEtale V
    let : Algebra M.C.functionField V.left.functionField := finiteEtaleFunctionFieldAlgebra V
    Module.finrank M.C.functionField V.left.functionField = 1 := by
  intro hV alg
  let d : V.left ⟶ M.C := V.hom
  have : IsFiniteEtale d := V.prop
  have : Etale d := inferInstance
  have hd : DenseRange d := finiteEtale_hom_denseRange_of_isConnected V
  have : FiniteDimensional M.C.functionField V.left.functionField :=
    finiteDimensional_functionField_of_finiteEtale_isConnected V
  have : Algebra.IsSeparable M.C.functionField V.left.functionField :=
    isSeparable_functionField_of_finiteEtale_isConnected V
  let p := d ≫ M.toBase
  have : IsProper p := inferInstanceAs (IsProper (d ≫ M.toBase))
  have : SmoothOfRelativeDimension 1 p :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (d ≫ M.toBase))
  let _ : Algebra k V.left.functionField := (baseToFunctionField p).toAlgebra
  let N := literalCurveModel p
  let φ : RatFunc k →ₐ[k] V.left.functionField :=
    { (d.denseFieldMap hd).comp M.ffEquiv.toRingHom with
      commutes' := fun a ↦ by
        change d.denseFieldMap hd (M.ffEquiv _) = baseToFunctionField p a
        rw [M.ffEquiv_algebraMap]
        exact DFunLike.congr_fun (functionFieldMap_comp_baseToFunctionField M.toBase d hd) a }
  refine RationalFunctionField.finrank_eq_one_of_unramified_parameter
    M.ffEquiv φ (fun _ ↦ rfl) ?_
  intro hint w
  let y := N.pointEquivPlace.symm w
  have hgen : N.C.fromSpecStalk (genericPoint N.C) ≫ d =
      Spec.map (CommRingCat.ofHom (N.ffEquiv.toRingHom.comp (φ.toRingHom.comp
        M.ffEquiv.symm.toRingHom))) ≫ M.C.fromSpecStalk (genericPoint M.C) := by
    have he : N.ffEquiv.toRingHom.comp (φ.toRingHom.comp M.ffEquiv.symm.toRingHom) =
        d.denseFieldMap hd := by
      apply RingHom.ext
      intro t
      exact congrArg (d.denseFieldMap hd) (M.ffEquiv.apply_symm_apply t)
    rw [he]
    exact (Spec_functionFieldMap_fromSpecStalk d hd).symm
  have h := N.ramificationIndexAlong_pointEquivPlace_eq_one_of_formallyUnramified M
    φ hint d rfl hgen y ⊤ trivial
      (inferInstanceAs (FormallyUnramified ((⊤ : V.left.Opens).ι ≫ d)))
  simpa only [y, Equiv.apply_symm_apply] using h

end EtaleFundamentalGroups
