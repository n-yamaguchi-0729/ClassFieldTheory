/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCurveOrders
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
import Nyll.SchemeTheory.RingTheory.CurveCovers.BoundedQuotients
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental
import StacksFrontier.AlgebraicGeometry.Curves.FunctionFieldCategories

/-! # Finiteness of bounded quotients of a proper geometric curve -/

public section

open CategoryTheory CategoryTheory.PreGaloisCategory Algebra.CurveCovers

namespace AlgebraicGeometry.FiniteEtale

universe u

variable {k L : Type u} [Field k] [IsAlgClosed k] [Field L] [IsSepClosed L]
    {X : Scheme.{u}} [IsIntegral X] [IsNormal X]

/-- A proper normal curve over an algebraically closed field has only finitely
many open normal subgroups of index at most a given integer. In particular
the bound need not be invertible in the ground field. -/
theorem finite_bounded_quotients_of_proper_curve
    (p : X ⟶ Spec (.of k)) [IsCurve k p] [IsProper p]
    (x : Spec (.of L) ⟶ X) (B : ℕ) :
    Set.Finite {N : OpenNormalSubgroup π₁ᵉᵗ(x) | N.toSubgroup.index ≤ B} := by
  let V : Variety k := { toScheme := X, structureMap := p }
  let : Algebra k X.functionField := varietyFunctionFieldAlgebra V
  have : Algebra.EssFiniteType k X.functionField := varietyFunctionField_essFiniteType V
  have ht : Algebra.trdeg k X.functionField = 1 :=
    (isCurve_iff_trdeg_functionField_eq_one V).mp inferInstance
  obtain ⟨t, ht, hf, hsep⟩ :=
    AlgebraicCurve.exists_separating_transcendental_of_trdeg_eq_one ht
  let Ω := SeparableClosure X.functionField
  let : Algebra k Ω :=
    ((algebraMap X.functionField Ω).comp (algebraMap k X.functionField)).toAlgebra
  have : IsScalarTower k X.functionField Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let j := X.fromSpecStalk (genericPoint X)
  have : QuasiCompact j :=
    { isCompact_preimage := fun U _ _ ↦ (Set.toFinite (j ⁻¹' U)).isCompact }
  have : IsDominant j := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint X
  have := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
  let π := fieldSourceAbsoluteGaloisHom X.functionField Ω j
  have hs := fieldSourceAbsoluteGaloisHom_surjective X.functionField Ω j
  let e := continuousConjAut (nonempty_fiber_iso (ξ X.functionField Ω ≫ j) x).some
  let ρ := (ContinuousMonoidHom.ofClass e).comp π
  refine finite_normal_quotients ht ρ (e.surjective.comp hs) ?_ B
  intro E _ hE
  have : IsProperVariety k p := {}
  have hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) := by
    dsimp only [j]
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq']
    exact (Spec.map_comp (StructureSheaf.toStalk k (p (genericPoint X)))
      (p.stalkMap (genericPoint X))).symm
  refine extendedOrder_of_proper p j hj E (le_trans ?_ hE)
  intro σ hσ
  change e (π σ) = 1
  change π σ = 1 at hσ
  rw [hσ, map_one]

end AlgebraicGeometry.FiniteEtale
