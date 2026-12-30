/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ArithmeticClosedPoint
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Examples
public import StacksFrontier.AlgebraicGeometry.NormalizationBirational.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.UniversalHomeomorphism
public import Nyll.SchemeTheory.Divisors.Reduced
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension

/-! # Integral closed curves on an arithmetic scheme and their finite normalizations -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))

/-- Horizontal and vertical closed integral curves, with the same index
for any two maps to the terminal scheme. -/
def ClosedCurve := {V : X.IdealSheafData //
  IsIntegral V.subscheme ∧ topologicalKrullDim V.subscheme = 1 ∧
  LocallyOfFiniteType (V.subschemeι ≫ p)}

namespace ClosedCurve

variable {p} (C : ClosedCurve p)

/-- Ideal of the reduced curve in the ambient scheme. -/
def ideal : X.IdealSheafData := C.val

instance : IsIntegral C.ideal.subscheme := C.property.1

theorem dimension : topologicalKrullDim C.ideal.subscheme = 1 := C.property.2.1

theorem support_injective :
    Function.Injective (fun D : ClosedCurve p ↦ D.ideal.support) := by
  intro D E h
  have he := congrArg Scheme.IdealSheafData.vanishingIdeal h
  rw [Scheme.IdealSheafData.vanishingIdeal_support, Scheme.IdealSheafData.vanishingIdeal_support,
    show D.ideal.radical = D.ideal from D.ideal.isReduced_of_subscheme,
    show E.ideal.radical = E.ideal from E.ideal.isReduced_of_subscheme] at he
  exact Subtype.ext he

instance [QuasiCompact p] [LocallyOfFiniteType p] : Countable (ClosedCurve p) :=
  have := isNoetherianRing_uliftInt.{u}
  have := p.countable_closeds_of_finiteType
  Function.Injective.countable support_injective

theorem nagata : IsNagataScheme C.ideal.subscheme :=
  have : LocallyOfFiniteType (C.ideal.subschemeι ≫ p) := C.property.2.2
  isNagataScheme_of_locallyOfFiniteType_over_uliftInt (C.ideal.subschemeι ≫ p)

theorem finite_components :
    ∀ U : C.ideal.subscheme.Opens, IsCompact (U : Set C.ideal.subscheme) →
      (irreducibleComponents U).Finite :=
  Stacks.AlgebraicGeometry.Normalization.finite_irreducibleComponents_of_isNagataScheme _ C.nagata

/-- The normalized integral curve. -/
def normalized : Scheme.{u} := C.ideal.subscheme.normalizationScheme C.finite_components

/-- Its projection to the original curve. -/
def normalize : C.normalized ⟶ C.ideal.subscheme :=
  C.ideal.subscheme.normalization C.finite_components

instance : IsFinite C.normalize := Scheme.isFinite_normalization C.nagata C.finite_components
instance : Surjective C.normalize := Scheme.surjective_normalization _ C.finite_components
instance : IsIntegral C.normalized := Scheme.isIntegral_normalizationScheme _ C.finite_components
instance : IsNormal C.normalized := Scheme.isNormal_normalizationScheme _ C.finite_components

theorem isBirational_normalize : IsBirational C.normalize :=
  Scheme.isBirational_normalization _ C.finite_components

theorem dimension_normalized : topologicalKrullDim C.normalized = 1 :=
  (topologicalKrullDim_eq_of_isIntegralHom_of_surjective C.normalize).trans C.dimension

/-- The finite morphism along which divisors are pushed to the ambient scheme. -/
def inclusion : C.normalized ⟶ X := C.normalize ≫ C.ideal.subschemeι

instance : IsFinite C.inclusion := by unfold inclusion; infer_instance

/-- Structure morphism of the normalized curve over the integers. -/
def base : C.normalized ⟶ Spec (.of (ULift.{u} ℤ)) := C.inclusion ≫ p

instance : LocallyOfFiniteType C.base := by
  have : LocallyOfFiniteType (C.ideal.subschemeι ≫ p) := C.property.2.2
  rw [base, inclusion, Category.assoc]
  infer_instance

instance [QuasiCompact p] : QuasiCompact C.base := by unfold base; infer_instance

instance [IsSeparated p] : IsSeparated C.base := by unfold base; infer_instance

end ClosedCurve

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
