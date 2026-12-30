/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataEtaleDescent
public import Nyll.SchemeTheory.Morphisms.ClosedPointResidue
import Nyll.SchemeTheory.Morphisms.ProjectiveConstants

/-! # Covering data in dimensions zero and one -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

variable [IsIntegral X]

theorem IsCoveringDatum.of_dimension_one [IsNormal X] (h : IsCoveringDatum p D)
    (hd : topologicalKrullDim X = 1) : D.Realizable := by
  obtain ⟨m⟩ := exists_curveModel p hd
  intro E _ _ z
  simpa only [SplittingRule.pull_id] using h.test m (𝟙 X) z

private theorem finite_field_etale {k F : Type u} [Field k] [Finite k] [Field F] [Finite F]
    (i : Spec (.of F) ⟶ Spec (.of k)) : Etale i := by
  let : Algebra k F := (Spec.preimage i).hom.toAlgebra
  have : Module.Finite k F := Module.Finite.of_finite
  have he : Spec.map (CommRingCat.ofHom (algebraMap k F)) = i := Spec.map_preimage _
  have hf : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F))) := by
    rw [IsFiniteEtale.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finiteEtale_algebraMap_iff]
    exact ⟨⟨Algebra.FormallyEtale.of_isSeparable k F,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩, inferInstance⟩
  rw [← he]
  infer_instance

theorem IsCoveringDatum.of_etale_field {k : Type u} [Field k] [Finite k]
    (h : IsCoveringDatum p D) (c : X ⟶ Spec (.of k)) [Etale c] : D.Realizable := by
  have := p.arithmetic_jacobson
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty (α := X)) isClosed_univ.isLocallyClosed
  have : Finite (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    c.finite_residueField_of_closed ⟨x, hx⟩
  let i := X.fromSpecResidueField x
  have : Etale (i ≫ c) := finite_field_etale (i ≫ c)
  have := Etale.of_comp i c
  apply h.of_realizable_pull (isRegular_of_smooth_over_field c) i
  exact SplittingRule.Effective.realizable (h.points i)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
