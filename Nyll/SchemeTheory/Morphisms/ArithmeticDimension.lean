/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ArithmeticCurveModel
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionDominant
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # Arithmetic dimension of the closure of a number-field point -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]

omit [LocallyOfFiniteType p] in
theorem dominant_of_nonclosed_integer_image (x : X)
    (hn : ¬ IsClosed ({p x} : Set (Spec (.of (ULift.{u} ℤ))))) : IsDominant p := by
  have he : p x = genericPoint (Spec (.of (ULift.{u} ℤ))) := by
    rw [genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext (arithmetic_prime_eq_bot _ hn)
  rw [isDominant_iff, DenseRange]
  apply Dense.mono _ (show Dense ({genericPoint (Spec (.of (ULift.{u} ℤ)))} :
    Set (Spec (.of (ULift.{u} ℤ)))) from
    dense_iff_closure_eq.mpr (isGenericPoint_def.mp (genericPoint_spec _)))
  exact Set.singleton_subset_iff.mpr ⟨x, he⟩

theorem arithmetic_dimension_pos_of_nonclosed (x : X)
    (hn : ¬ IsClosed ({p x} : Set (Spec (.of (ULift.{u} ℤ))))) : 0 < topologicalKrullDim X := by
  have := jacobsonSpace_spec_uliftInt.{u}
  by_contra! h
  exact hn (p.closedPoints_subset_preimage_closedPoints
    (Stacks.Topology.Dimension.isClosed_singleton_of_topologicalKrullDim_le_zero h x))

/-- A dense point with algebraic coordinates forces a horizontal
finite type model to have dimension exactly one, including at bad primes. -/
theorem arithmetic_dimension_of_algebraic [IsIntegral X] (x : X)
    (hn : ¬ IsClosed ({p x} : Set (Spec (.of (ULift.{u} ℤ)))))
    {K : Type u} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] (e : X.functionField →+* K) :
    topologicalKrullDim X = 1 := by
  have := dominant_of_nonclosed_integer_image p x hn
  have := isNoetherianRing_uliftInt.{u}
  let S := Spec (.of (ULift.{u} ℤ))
  have hs : topologicalKrullDim S ≤ 1 := by
    change topologicalKrullDim (PrimeSpectrum (ULift.{u} ℤ)) ≤ 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      ringKrullDim_eq_of_ringEquiv ULift.ringEquiv]
    exact Ring.krullDimLE_iff.mp inferInstance
  let := (functionFieldMap p).toAlgebra
  have : CharZero X.functionField := e.charZero
  have : CharZero S.functionField := (functionFieldMap p).charZero
  have : Algebra.IsAlgebraic ℚ X.functionField :=
    Algebra.IsAlgebraic.of_injective e.toRatAlgHom e.injective
  have : IsScalarTower ℚ S.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic S.functionField X.functionField :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) S.functionField
  have h := topologicalKrullDim_le_add_trdeg p
  simp only [trdeg_eq_zero, map_zero, WithBot.coe_zero, add_zero] at h
  refine le_antisymm (h.trans hs) ?_
  simpa using (ENat.WithBot.add_one_le_iff (n := 0)).mpr
    (arithmetic_dimension_pos_of_nonclosed p x hn)

end AlgebraicGeometry
