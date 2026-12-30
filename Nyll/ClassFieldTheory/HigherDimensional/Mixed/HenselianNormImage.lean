/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianModelNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveNormImage

/-! # Norms from connected covers on the henselian and completed presentations

The norm images on the two kinds of curves are open, even for non-Galois covers.
This yields equality with the inverse image of the full norm subgroup and identifies
the two actual norm quotients. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory ProCGroups.Abelian

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

namespace CurveModel

variable {T Y : Scheme.{u}} [IsIntegral T] [IsIntegral Y]
    (m : CurveModel T) (n : CurveModel Y) (f : T ⟶ Y) [IsFiniteEtale f]

theorem isOpen_henselianPush_range : IsOpen (Set.range (m.henselianPush n f)) := by
  have := surjective_of_finite_curves f m.dimension n.dimension
  have := n.jacobson
  cases m with
  | vertical v c =>
    cases n with
    | vertical w d =>
      obtain rfl := vertical_base_unique v w c d f
      rw [henselianPush_vertical]
      exact isOpen_henselianCurvePush_range c d f (vertical_commutes v c d f)
    | horizontal K j =>
      exfalso
      apply horizontal_base K j
      rw [← generic_base_eq f, vertical_base v c]
      exact v.property
  | horizontal L i =>
    cases n with
    | vertical v c =>
      exfalso
      apply horizontal_base L i
      rw [generic_base_eq f, vertical_base v c]
      exact v.property
    | horizontal K j =>
      obtain ⟨_, hf⟩ := Arithmetic.exists_algebra_of_model_map K L j i f
      rw [henselianPush_horizontal f K L j i hf]
      exact Arithmetic.isOpen_henselianNorm_range K L _ _
        (Arithmetic.maps_places K L j i f hf) (Arithmetic.finite_missing_places K j)

end CurveModel

variable [ConnectedSpace X] (W : FiniteEtale X) [ConnectedSpace W.left]

theorem isOpen_henselianNormSubgroup :
    IsOpen (henselianNormSubgroup p W : Set (HenselianClasses p)) :=
  isOpen_henselianNorm_of_curves p W fun C V _ _ m =>
    m.isOpen_henselianPush_range C.model V.hom

theorem henselianNormSubgroup_eq :
    henselianNormSubgroup p W = (normSubgroup p W).comap (henselianInclusion p) :=
  henselianNorm_eq_comap_of_open p W (isOpen_henselianNormSubgroup p W)

/-- The inclusion induces a homeomorphism modulo norms from any connected cover. -/
def henselianNormEquiv :
    (HenselianClasses p ⧸ henselianNormSubgroup p W) ≃ₜ+ (Classes p ⧸ normSubgroup p W) :=
  ProCGroups.denseOpenQuotientAddEquiv (henselianInclusion p)
    (continuous_henselianInclusion p) (dense_henselianInclusion p)
    (henselianNormSubgroup p W) ⟨normSubgroup p W, isOpen_normSubgroup p W⟩
    (henselianNormSubgroup_eq p W).symm

@[simp]
theorem henselianNormEquiv_mk (a : HenselianClasses p) :
    henselianNormEquiv p W (QuotientAddGroup.mk' (henselianNormSubgroup p W) a) =
      QuotientAddGroup.mk' (normSubgroup p W) (henselianInclusion p a) := rfl

@[simp]
theorem henselianNormEquiv_symm_cycles (d : ZeroCycle X) :
    (henselianNormEquiv p W).symm (QuotientAddGroup.mk' (normSubgroup p W) (cycles p d)) =
      QuotientAddGroup.mk' (henselianNormSubgroup p W) (henselianCycles p d) := by
  apply (henselianNormEquiv p W).injective
  rw [ContinuousAddEquiv.apply_symm_apply, henselianNormEquiv_mk, henselianInclusion_cycles]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
