/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveFiniteRay
public import Mathlib.Topology.Instances.ZMod

/-! # The geometric and arithmetic factors of each finite ray quotient -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicCurve Topology
open EtaleFundamentalGroups.Inertia FunctionField.RayClass
open ProCGroups.InverseSystems AlgebraicGeometry.FiniteEtale ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral curveRayAddCommGroup
  discreteTopology_curveRayClasses instAddCommGroupAddInverseLimit

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "u₀" => curveDegreeGenerator c
local notation "D" => curveRayModulus c
local notation "hD" => curveRayModulus_interior c

/-- The geometric part of a finite quotient. -/
theorem curveRayZeroProjection_eq_zero (i : ℕ) (a : (curveDegree c).ker) :
    curveRayZeroProjection c i a = 0 ↔ a.val ∈ curveRayUnits c (D i) := by
  rw [← curveRayProjection_eq_zero]
  constructor
  · intro ha
    exact congrArg (fun b : (curveRayDegree c (D i)).ker => b.val) ha
  exact fun h => Subtype.ext h

variable (i : CurveRayIndex)

/-- The ordinary ray of the degree-zero part and the integer
coordinate modulo the specified positive number. -/
def curveFiniteRayPair :
    CurveClasses c →+ (curveRayZeroSystem c).X i.level × ZMod i.modulus :=
  ((curveRayZeroProjection c i.level).toAddMonoidHom.comp (curveDegreeZeroPart c)).prod
    ((Int.castRingHom (ZMod i.modulus)).toAddMonoidHom.comp (curveDegreeCoordinate c))

theorem curveFiniteRayPair_apply (a : CurveClasses c) :
    curveFiniteRayPair c i a = (curveRayZeroProjection c i.level (curveDegreeZeroPart c a),
      (curveDegreeCoordinate c a : ZMod i.modulus)) := rfl

theorem surjective_curveFiniteRayPair : Function.Surjective (curveFiniteRayPair c i) := by
  rintro ⟨g, t⟩
  obtain ⟨a, ha⟩ := surjective_curveRayZeroProjection c i.level g
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective t
  obtain ⟨x, hx⟩ := (curveDegreeSplitting c).surjective (a, b)
  have he : curveDegreeZeroPart c x = a := congrArg Prod.fst hx
  have he' : curveDegreeCoordinate c x = b := congrArg Prod.snd hx
  exact ⟨x, by rw [curveFiniteRayPair_apply, he, he', ha, hb]⟩

theorem curveFiniteRayPair_eq_zero (a : CurveClasses c) :
    curveFiniteRayPair c i a = 0 ↔
      (a - curveDegreeCoordinate c a • u₀) ∈ curveRayUnits c (D i.level) ∧
      (i.modulus : ℤ) ∣ curveDegreeCoordinate c a := by
  rw [curveFiniteRayPair_apply, Prod.mk_eq_zero, curveRayZeroProjection_eq_zero,
    curveDegreeZeroPart_val, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem curveFiniteRayPair_ker :
    (curveFiniteRayPair c i).ker = curveFiniteRayRelations c i := by
  apply le_antisymm
  · intro a ha
    obtain ⟨hz, n, hn⟩ := (curveFiniteRayPair_eq_zero c i a).mp ha
    refine AddSubgroup.mem_sup.mpr ⟨_, hz, curveDegreeCoordinate c a • u₀, ?_, sub_add_cancel _ _⟩
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨n, ?_⟩
    rw [hn, mul_comm, mul_smul, natCast_zsmul]
  refine sup_le (fun a ha => ?_) (AddSubgroup.zmultiples_le.mpr ?_)
  · have he := (curveDegreeCoordinate_eq_zero c a).mpr
      (curveRayUnits_le_degree_ker c (D i.level) ha)
    apply (curveFiniteRayPair_eq_zero c i a).mpr
    rw [he, zero_smul, sub_zero]
    exact ⟨ha, dvd_zero _⟩
  apply (curveFiniteRayPair_eq_zero c i _).mpr
  rw [map_nsmul, curveDegreeCoordinate_generator, nsmul_eq_mul, mul_one, natCast_zsmul, sub_self]
  exact ⟨AddSubgroup.zero_mem _, dvd_refl _⟩

/-- The degree modulus contributes a genuine cyclic factor of order
`i.modulus`. Using a generator of the degree image covers curves
without rational points as well. -/
def curveFiniteRaySplit : (curveFiniteRaySystem c).X i ≃ₜ+
    (curveRayZeroSystem c).X i.level × ZMod i.modulus :=
  ⟨QuotientAddGroup.liftEquiv _ (surjective_curveFiniteRayPair c i)
    (curveFiniteRayPair_ker c i).symm, continuous_of_discreteTopology,
    continuous_of_discreteTopology⟩

theorem curveFiniteRaySplit_map (a : CurveClasses c) :
    curveFiniteRaySplit c i (curveFiniteRayMap c i a) =
      (curveRayZeroProjection c i.level (curveDegreeZeroPart c a),
        (curveDegreeCoordinate c a : ZMod i.modulus)) := rfl

theorem curveFiniteRaySplit_transition {j : CurveRayIndex} (h : i ≤ j)
    (a : (curveFiniteRaySystem c).X j) :
    curveFiniteRaySplit c i ((curveFiniteRaySystem c).map h a) =
      ((curveRayZeroSystem c).map h.1 (curveFiniteRaySplit c j a).1,
        ZMod.castHom h.2 (ZMod i.modulus) (curveFiniteRaySplit c j a).2) := by
  obtain ⟨b, rfl⟩ := surjective_curveFiniteRayMap c j a
  have hc : (curveFiniteRaySystem c).map h (curveFiniteRayMap c j b) = curveFiniteRayMap c i b :=
    congrFun (compatible_curveFiniteRayMap c i j h) b
  rw [hc, curveFiniteRaySplit_map, curveFiniteRaySplit_map, map_intCast]
  exact Prod.ext (congrFun (compatible_curveRayZeroProjection c _ _ h.1) _).symm rfl

end HigherDimensionalClassFieldTheory.Wiesend
