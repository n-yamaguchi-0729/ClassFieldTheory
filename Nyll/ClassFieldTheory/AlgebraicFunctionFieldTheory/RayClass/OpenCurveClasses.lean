/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorUnits
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.AbsoluteConstantDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.ClassGroup.NormalizedDegreeSurjective
public import Nyll.GaloisCohomology.ProfiniteIntegers.QuotientSequence

/-! # Idèle classes with no conductor bound at the boundary -/

@[expose] public section

noncomputable section

open AlgebraicCurve ClassFormation LocalClassFieldTheory

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [HasPrincipalDivisors k K]
  {I : Type*} (v : I → Place k K)

/-- The idèle class group modulo the ordinary units at all interior
places. In particular the entire multiplicative completion, including
its higher units, is retained at each boundary place before passing
to classes. -/
abbrev OpenCurveClasses := IdeleClassGroup k K ⧸ interiorUnitClasses v

/-- Forget interior units. -/
def toOpenCurveClasses : IdeleClassGroup k K →* OpenCurveClasses v :=
  QuotientGroup.mk' _

/-- The degree on the open curve uses the full field of constants. -/
def openCurveDegree : OpenCurveClasses v →* Multiplicative ℤ :=
  QuotientGroup.lift _ IdeleClassGroup.normalizedDegree (by
    rw [IdeleClassGroup.normalizedDegree_ker]
    exact interiorUnitClasses_le_degreeZero v)

@[simp]
theorem openCurveDegree_mk (c : IdeleClassGroup k K) :
    openCurveDegree v (toOpenCurveClasses v c) = IdeleClassGroup.normalizedDegree c := rfl

variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K]

/-- Every signed degree occurs even when no degree-one place exists. -/
theorem openCurveDegree_surjective : Function.Surjective (openCurveDegree v) := by
  intro n
  obtain ⟨a, ha⟩ := IdeleClassGroup.normalizedDegree_surjective (k := k) (K := K) n
  exact ⟨toOpenCurveClasses v a, ha⟩

/-- With no conductor bound the degree-zero part is still compact. -/
theorem isCompact_openCurveDegree_ker :
    IsCompact ((openCurveDegree v).ker : Set (OpenCurveClasses v)) := by
  have he : ((openCurveDegree v).ker : Set (OpenCurveClasses v)) =
      toOpenCurveClasses v '' (IdeleClassGroup.degreeZero (k := k) (K := K) : Set _) := by
    ext a
    obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective (interiorUnitClasses v) a
    constructor
    · intro h
      exact ⟨c, (IdeleClassGroup.normalizedDegree_eq_one_iff c).mp h, rfl⟩
    · rintro ⟨b, hb, he⟩
      rw [← he]
      exact (IdeleClassGroup.normalizedDegree_eq_one_iff b).mpr hb
  rw [he]
  exact IdeleClassGroup.isCompact_degreeZero.image QuotientGroup.continuous_mk

/-- Descend absolute Artin reciprocity along a profinite quotient whose
kernel consists precisely of the closed interior inertia subgroup. -/
theorem openCurveClasses_sequence {B : Type*} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    (p : localAbsoluteAbelianProfinite K →ₜ* B) (hp : Function.Surjective p)
    (hker : p.toMonoidHom.ker = (⨆ i, placeArtinUnitImage (v i) 0).topologicalClosure) :
    ∃ (ρ : OpenCurveClasses v →ₜ* B) (D : B →ₜ* Multiplicative ZHat),
      (∀ a, ρ (toOpenCurveClasses v a) = p (absoluteArtin k K a)) ∧
      (∀ g, D (p g) = absoluteAbelianDegree k K g) ∧
      Function.Injective ρ ∧ DenseRange ρ ∧ Function.MulExact ρ (degreeDefect D) ∧
      Function.Surjective (degreeDefect D) ∧
      ∃ e : (openCurveDegree v).ker ≃ₜ* D.toMonoidHom.ker, ∀ a, (e a).val = ρ a.val := by
  let d := IdeleClassGroup.normalizedDegree (k := k) (K := K)
  have hle : interiorUnitClasses v ≤ d.ker := by
    rw [IdeleClassGroup.normalizedDegree_ker]
    exact interiorUnitClasses_le_degreeZero v
  have hc : IsCompact (d.ker : Set (IdeleClassGroup k K)) := by
    rw [IdeleClassGroup.normalizedDegree_ker]
    exact IdeleClassGroup.isCompact_degreeZero
  obtain ⟨t, ht⟩ := IdeleClassGroup.exists_positive_normalizedDegree (k := k) (K := K)
  exact geometric_sequence_quotient d (absoluteArtin k K) (absoluteAbelianDegree k K)
    (fun a ↦ congrArg Multiplicative.toAdd (absoluteAbelianDegree_artin k K a))
    absoluteArtin_injective (absoluteArtin_denseRange k K) hc ht p hp (interiorUnitClasses v)
    hle ((interiorUnitClasses_artin v).trans hker.symm)

end FunctionField.RayClass
