/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveDegree
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenCurveCharacter
public import Nyll.ProCGroups.InverseSystems.AdditiveQuotients
public import Mathlib.Topology.Algebra.Group.Neighborhood

/-! # Finite arithmetic ray quotients in two indices

The boundary exponent increases in the usual order. The positive
degree modulus increases in the divisibility order. The second
relation imposes a multiple of an actual cycle of primitive degree. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicCurve Topology
open EtaleFundamentalGroups.Inertia FunctionField.RayClass
open ProCGroups.InverseSystems AlgebraicGeometry.FiniteEtale ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral curveRayAddCommGroup
  discreteTopology_curveRayClasses instAddCommGroupAddInverseLimit

/-- The two independent bounds on ramification and degree. -/
structure CurveRayIndex where
  /-- Multiplicity at every omitted place. -/
  level : ℕ
  /-- Modulus for the normalized degree. -/
  modulus : ℕ
  /-- Each arithmetic quotient has finite order. -/
  pos : 0 < modulus

instance : Preorder CurveRayIndex where
  le i j := i.level ≤ j.level ∧ i.modulus ∣ j.modulus
  le_refl _ := ⟨le_rfl, dvd_refl _⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, dvd_trans h.2 h'.2⟩

instance : Nonempty CurveRayIndex := ⟨⟨0, 1, Nat.one_pos⟩⟩

instance : IsDirectedOrder CurveRayIndex where
  directed i j := ⟨⟨max i.level j.level, i.modulus * j.modulus, Nat.mul_pos i.pos j.pos⟩,
    ⟨le_max_left _ _, dvd_mul_right _ _⟩, ⟨le_max_right _ _, dvd_mul_left _ _⟩⟩

instance (i : CurveRayIndex) : NeZero i.modulus := ⟨i.pos.ne'⟩

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "u₀" => curveDegreeGenerator c
local notation "D" => curveRayModulus c
local notation "hD" => curveRayModulus_interior c

/-- The two relations are the ray congruence and the chosen arithmetic
period, respectively. -/
def curveFiniteRayRelations (i : CurveRayIndex) : AddSubgroup (CurveClasses c) :=
  curveRayUnits c (D i.level) ⊔ AddSubgroup.zmultiples (i.modulus • u₀)

theorem antitone_curveFiniteRayRelations : Antitone (curveFiniteRayRelations c) := by
  intro i j hij
  refine sup_le_sup (curveRayUnits_antitone c (curveRayModulus_mono c hij.1))
    (AddSubgroup.zmultiples_le.mpr ?_)
  obtain ⟨a, ha⟩ := hij.2
  rw [ha, Nat.mul_comm, mul_smul]
  exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

theorem isOpen_curveFiniteRayRelations (i : CurveRayIndex) :
    IsOpen (curveFiniteRayRelations c i : Set (CurveClasses c)) := by
  apply AddSubgroup.isOpen_of_mem_nhds
  refine Filter.mem_of_superset
    ((isOpen_curveRayUnits c (D i.level)).mem_nhds (AddSubgroup.zero_mem _)) ?_
  exact show curveRayUnits c (D i.level) ≤ curveFiniteRayRelations c i from le_sup_left

/-- The two-variable inverse system of discrete arithmetic quotients. -/
abbrev curveFiniteRaySystem : InverseSystem (I := CurveRayIndex) :=
  discreteAddQuotientSystem (curveFiniteRayRelations c) (antitone_curveFiniteRayRelations c)

instance (i : CurveRayIndex) : Finite ((curveFiniteRaySystem c).X i) := by
  apply (finite_curve_quotient_iff c _ (isOpen_curveFiniteRayRelations c i)).mpr
  intro h
  have hm : curveDegree c (i.modulus • u₀) ∈
      (curveFiniteRayRelations c i).map (curveDegree c) :=
    ⟨_, AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _), rfl⟩
  rw [h, AddSubgroup.mem_bot, map_nsmul, nsmul_eq_mul] at hm
  exact (mul_pos (Int.natCast_pos.mpr i.pos) (curveDegreeGenerator_pos c)).ne' hm

/-- Projection to a finite stage with both congruences imposed. -/
def curveFiniteRayMap (i : CurveRayIndex) :
    CurveClasses c →ₜ+ (curveFiniteRaySystem c).X i where
  toAddMonoidHom := toDiscreteAddQuotient _ _ i
  continuous_toFun := by
    let q := toDiscreteAddQuotient (curveFiniteRayRelations c)
      (antitone_curveFiniteRayRelations c) i
    apply continuous_of_tendsto_nhds_zero q
    intro U hU
    change q ⁻¹' U ∈ 𝓝 (0 : CurveClasses c)
    refine Filter.mem_of_superset ((isOpen_curveFiniteRayRelations c i).mem_nhds
      (AddSubgroup.zero_mem _)) fun a ha => ?_
    have h0 : q a = 0 := (toDiscreteAddQuotient_eq_zero _ _ i a).mpr ha
    exact (show q a ∈ U from h0 ▸ mem_of_mem_nhds hU)

theorem curveFiniteRayMap_eq_zero (i : CurveRayIndex) (a : CurveClasses c) :
    curveFiniteRayMap c i a = 0 ↔ a ∈ curveFiniteRayRelations c i :=
  toDiscreteAddQuotient_eq_zero _ _ i a

theorem surjective_curveFiniteRayMap (i : CurveRayIndex) :
    Function.Surjective (curveFiniteRayMap c i) :=
  toDiscreteAddQuotient_surjective _ _ i

theorem compatible_curveFiniteRayMap :
    (curveFiniteRaySystem c).CompatibleMaps (fun i => curveFiniteRayMap c i) :=
  fun _ _ hij => funext (map_toDiscreteAddQuotient _ _ hij)

end HigherDimensionalClassFieldTheory.Wiesend
