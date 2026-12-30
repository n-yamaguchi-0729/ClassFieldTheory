/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveModel
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.OpenCurve
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Dimension and normality of the two curve models -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

namespace CurveModel

variable {T : Scheme.{u}} (m : CurveModel T)

variable [IsIntegral T]

include m in
theorem normal : IsNormal T := by
  cases m with
  | vertical v c =>
    have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
    have := Smooth.isNormalIntegral_of_isIntegral c
    exact IsNormalIntegral.isNormal T
  | horizontal K j =>
    have := IsNormalIntegral.of_isOpenImmersion j
    exact IsNormalIntegral.isNormal T

include m in
omit [IsIntegral T] in
theorem jacobson : JacobsonSpace T := by
  cases m with
  | vertical v c => exact LocallyOfFiniteType.jacobsonSpace c
  | horizontal K j =>
    have := Arithmetic.jacobson_spec_integers K
    exact LocallyOfFiniteType.jacobsonSpace j

theorem dimension_numberRing_open (K : Type u) [Field K] [NumberField K]
    (j : T ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j] : topologicalKrullDim T = 1 := by
  apply le_antisymm
  · refine j.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans ?_
    change topologicalKrullDim (PrimeSpectrum (𝓞 K)) ≤ 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact Ring.krullDimLE_iff.mp inferInstance
  · suffices 0 < topologicalKrullDim T by
      simpa using (ENat.WithBot.add_one_le_iff (n := 0)).mpr this
    by_contra! hd
    let a := Arithmetic.genericSource K j
    let x := a (genericPoint (Spec (.of K)))
    have hc := Stacks.Topology.Dimension.isClosed_singleton_of_topologicalKrullDim_le_zero hd x
    have := Arithmetic.finite_residueField K j ⟨x, hc⟩
    obtain ⟨c, _⟩ := a.exists_factor_residue_of_closed_generic hc
    obtain ⟨φ, _⟩ := Spec.homEquiv.symm.surjective c
    have : CharZero (T.residueField x) := φ.hom.charZero
    exact not_finite (T.residueField x)

include m in
theorem dimension : topologicalKrullDim T = 1 := by
  cases m with
  | vertical v c => exact IsCurve.topologicalKrullDim_eq_one (f := c)
  | horizontal K j => exact dimension_numberRing_open K j

end CurveModel

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
