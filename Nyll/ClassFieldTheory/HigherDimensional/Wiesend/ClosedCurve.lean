/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.Construction.SmoothNormalization
public import Nyll.SchemeTheory.Morphisms.CountableFiniteType
import Nyll.SchemeTheory.Divisors.Reduced
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension

/-! # The index of closed curves and their smooth normalizations -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))

/-- All integral closed curves, counted once via the defining ideal sheaf. -/
def ClosedCurve := {V : X.IdealSheafData // IsCurve k (V.subschemeι ≫ p)}

namespace ClosedCurve

variable {p} (C : ClosedCurve p)

/-- Ideal sheaf of the original, possibly singular, curve. -/
def ideal : X.IdealSheafData := C.val

/-- Structure map of the original curve. -/
def structureMap := C.ideal.subschemeι ≫ p

instance : IsCurve k C.structureMap := C.property

instance : IsIntegral C.ideal.subscheme :=
  (inferInstance : IsVariety k C.structureMap).toIsIntegral

theorem ideal_injective : Function.Injective (ideal (p := p)) := fun _ _ h ↦ Subtype.ext h

/-- The integral scheme structure is determined by the supporting set. -/
theorem support_injective : Function.Injective (fun C : ClosedCurve p ↦ C.ideal.support) := by
  intro C D h
  have he := congrArg Scheme.IdealSheafData.vanishingIdeal h
  rw [Scheme.IdealSheafData.vanishingIdeal_support, Scheme.IdealSheafData.vanishingIdeal_support,
    show C.ideal.radical = C.ideal from C.ideal.isReduced_of_subscheme,
    show D.ideal.radical = D.ideal from D.ideal.isReduced_of_subscheme] at he
  exact ideal_injective he

instance [Countable k] [LocallyOfFiniteType p] [QuasiCompact p] : Countable (ClosedCurve p) :=
  have := p.countable_closeds_of_finiteType
  Function.Injective.countable support_injective

/-- The actual normalization of the closed curve. -/
def normalized : Scheme.{u} := normalizationSchemeOverField k C.structureMap

/-- Normalization morphism. -/
def normalize : C.normalized ⟶ C.ideal.subscheme := normalizationOverField k C.structureMap

instance : IsFinite C.normalize := isFinite_normalizationOverField k C.structureMap
instance : IsDominant C.normalize := isDominant_normalizationOverField k C.structureMap

theorem isBirational_normalize : IsBirational C.normalize :=
  Scheme.isBirational_normalization _ (finite_irreducibleComponents_of_locallyOfFiniteType k
    C.structureMap)

/-- The morphism used to push a divisor on the normalization to the ambient scheme. -/
def inclusion : C.normalized ⟶ X := C.normalize ≫ C.ideal.subschemeι

instance : IsFinite C.inclusion := by unfold inclusion; infer_instance

/-- Structure morphism of the normalization. -/
def base : C.normalized ⟶ Spec (.of k) := C.normalize ≫ C.structureMap

@[reassoc]
theorem inclusion_base : C.inclusion ≫ p = C.base := Category.assoc _ _ _

instance : IsNormal C.normalized :=
  Scheme.isNormal_normalizationScheme _
    (finite_irreducibleComponents_of_locallyOfFiniteType k C.structureMap)

instance : IsCurve k C.base where
  toIsVariety := isVariety_normalizationOverField k C.structureMap
  topologicalKrullDim_eq_one :=
    (topologicalKrullDim_eq_of_isIntegralHom_of_surjective C.normalize).trans
      (IsCurve.topologicalKrullDim_eq_one (k := k) (f := C.structureMap))

instance : IsIntegral C.normalized := (inferInstance : IsVariety k C.base).toIsIntegral

instance [PerfectField k] : SmoothOfRelativeDimension 1 C.base :=
  smooth_curve_of_normal C.base (IsCurve.topologicalKrullDim_eq_one (k := k) (f := C.base))

instance [IsProper p] : IsProper C.base := by
  rw [← C.inclusion_base]
  infer_instance

end ClosedCurve

end HigherDimensionalClassFieldTheory.Wiesend
