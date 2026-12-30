/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianApproximation
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianQuotient

/-! # The discrete ray quotients of the henselian presentation -/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {I : Type*}
    (v : I → Place k K)

open Topology ProCGroups

variable [HasPrincipalDivisors k K] (m : Modulus k K) (h : ∀ i, m (v i) = 0)

/-- Reduce a henselian class at the specified modulus. -/
def henselianBoundaryReduction (h : ∀ i, m (v i) = 0) :
    henselianOpenCurveClasses v →* RayClassGroup m :=
  (boundaryReduction v m h).comp (henselianOpenCurveClasses v).subtype

theorem henselianBoundaryReduction_ker : (henselianBoundaryReduction v m h).ker =
    (boundaryUnits v m).comap (henselianOpenCurveClasses v).subtype := by
  rw [henselianBoundaryReduction, ← MonoidHom.comap_ker, boundaryReduction_ker]

theorem henselianBoundaryReduction_idele (a : henselianIdeles v) :
    henselianBoundaryReduction v m h (henselianProjection v a) =
      QuotientGroup.mk' (rayClassSubgroup m) (IdeleClassGroup.mk a.val) := rfl

theorem degree_henselianBoundaryReduction (a : henselianOpenCurveClasses v) :
    degree m (henselianBoundaryReduction v m h a) = openCurveBaseDegree v a.val := by
  obtain ⟨b, rfl⟩ := (isQuotientMap_henselianProjection v).surjective a
  rfl

theorem continuous_henselianBoundaryReduction : Continuous (henselianBoundaryReduction v m h) := by
  apply (isQuotientMap_henselianProjection v).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp (QuotientGroup.continuous_mk.comp continuous_subtypeVal)

variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K]

/-- All ray classes, including their degrees, lift to henselian classes. -/
theorem surjective_henselianBoundaryReduction :
    Function.Surjective (henselianBoundaryReduction v m h) := by
  intro c
  obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective (rayClassSubgroup m) c
  obtain ⟨a, rfl⟩ := IdeleClassGroup.mk_surjective d
  obtain ⟨b, hb, hba⟩ := exists_henselianIdele_mod v m a
  refine ⟨henselianProjection v ⟨b, hb⟩, ?_⟩
  rw [henselianBoundaryReduction_idele, ← div_eq_one, ← map_div]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨b / a, hba, map_div IdeleClassGroup.mk b a⟩

theorem isQuotientMap_henselianBoundaryReduction :
    IsQuotientMap (henselianBoundaryReduction v m h) := by
  have := QuotientGroup.discreteTopology (isOpen_rayClassSubgroup m)
  exact (show IsOpenMap (henselianBoundaryReduction v m h) from
    fun _ _ => isOpen_discrete _).isQuotientMap
      (continuous_henselianBoundaryReduction v m h) (surjective_henselianBoundaryReduction v m h)

/-- The full ray class group with its topology is unchanged by henselization.
In particular, there is no passage to a finite-index subgroup of degrees. -/
def henselianRayEquiv (h : ∀ i, m (v i) = 0) :
    (henselianOpenCurveClasses v ⧸ (henselianBoundaryReduction v m h).ker) ≃ₜ* RayClassGroup m :=
  quotientComparison (QuotientGroup.mk' _) (henselianBoundaryReduction v m h)
    (QuotientGroup.isQuotientMap_mk _) (isQuotientMap_henselianBoundaryReduction v m h)
    (QuotientGroup.ker_mk' _)

theorem henselianRayEquiv_mk (a : henselianOpenCurveClasses v) :
    henselianRayEquiv v m h (QuotientGroup.mk a) = henselianBoundaryReduction v m h a :=
  quotientComparison_apply _ _ _ _ _ a

end FunctionField.RayClass
