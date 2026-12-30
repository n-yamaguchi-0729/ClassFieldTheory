/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveFiniteRayArtin

/-! # Integral degree and profinite degree in the two ray limits

Finite congruences on degree enlarge the limit. The obstruction to
lifting back through the comparison map is precisely the class of
the arithmetic degree modulo the integers. -/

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

local notation "S" => curveFiniteRaySystem c
local notation "R" => curveRaySystem c

/-- The comparison from the full integral ray limit to the double
finite limit, defined independently of any base point. -/
def curveRayCompletionMap : (R).inverseLimit →ₜ+ (S).inverseLimit where
  toAddMonoidHom :=
    ((S).addGroupLift (curveFiniteRayMap c) (compatible_curveFiniteRayMap c)).toAddMonoidHom.comp
      (curveRayLimitEquiv c).symm.toAddMonoidHom
  continuous_toFun :=
    ((S).addGroupLift (curveFiniteRayMap c) (compatible_curveFiniteRayMap c)).continuous.comp
      (curveRayLimitEquiv c).symm.continuous

theorem curveRayCompletionMap_projection (i : CurveRayIndex) (a : (R).inverseLimit) :
    (S).projection i (curveRayCompletionMap c a) =
      curveFiniteRayMap c i ((curveRayLimitEquiv c).symm a) := rfl

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)

local notation "Π" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))
local notation "δ" =>
  MonoidHom.toAdditiveLeft (ContinuousMonoidHom.toMonoidHom (profiniteDegree c z))

theorem curveRayCompletionMap_artin (a : CurveClasses c) :
    curveRayCompletionMap c (curveRayLimitEquiv c a) =
      curveArithmeticRayEquiv c z (curveArtin c z a) := by
  apply (S).ext
  intro i
  rw [curveRayCompletionMap_projection, ContinuousAddEquiv.symm_apply_apply,
    curveArithmeticRayEquiv_artin]

include z in
theorem injective_curveRayCompletionMap : Function.Injective (curveRayCompletionMap c) := by
  intro a b
  obtain ⟨a, rfl⟩ := (curveRayLimitEquiv c).surjective a
  obtain ⟨b, rfl⟩ := (curveRayLimitEquiv c).surjective b
  rw [curveRayCompletionMap_artin c z, curveRayCompletionMap_artin c z]
  exact fun h => congrArg (curveRayLimitEquiv c) (injective_curveArtin c z
    ((curveArithmeticRayEquiv c z).injective h))

include z in
theorem dense_curveRayCompletionMap : DenseRange (curveRayCompletionMap c) := by
  have hd := (curveArithmeticRayEquiv c z).surjective.denseRange.comp
    (dense_curveArtin c z) (curveArithmeticRayEquiv c z).continuous
  refine Dense.mono ?_ hd
  rintro _ ⟨a, rfl⟩
  exact ⟨_, curveRayCompletionMap_artin c z a⟩

theorem profiniteDegree_curveArtin (a : CurveClasses c) :
    (δ) (curveArtin c z a) = (curveDegree c a : ZHat) := by
  obtain ⟨b, rfl⟩ := (curveEquiv c).surjective a
  rw [curveEquiv_reciprocity, curveEquiv_degree]
  exact profiniteDegree_reciprocity c z b

/-- Recover the original arithmetic degree on all elements, retaining
the factor given by the degree of the chosen generator. -/
theorem zHatReduction_curveFiniteRayArtin (i : CurveRayIndex) (g : Π) :
    zHatReduction i.modulus i.pos ((δ) g) =
      (curveFiniteRaySplit c i (curveFiniteRayArtin c z i g)).2 *
        (curveDegree c u₀ : ZMod i.modulus) := by
  have hc : Continuous (δ) := (profiniteDegree c z).continuous
  have he : (fun b : Π => zHatReduction i.modulus i.pos ((δ) b)) =
      (fun b : Π => (curveFiniteRaySplit c i (curveFiniteRayArtin c z i b)).2 *
        (curveDegree c u₀ : ZMod i.modulus)) := by
    apply (dense_curveArtin c z).equalizer
      ((zHatReduction i.modulus i.pos).continuous.comp hc)
      ((continuous_snd.comp ((curveFiniteRaySplit c i).continuous.comp
        (curveFiniteRayArtin c z i).continuous)).mul continuous_const)
    funext a
    change zHatReduction i.modulus i.pos ((δ) (curveArtin c z a)) =
      (curveFiniteRaySplit c i (curveFiniteRayArtin c z i (curveArtin c z a))).2 *
        (curveDegree c u₀ : ZMod i.modulus)
    rw [profiniteDegree_curveArtin, zHatReduction_intCast, curveFiniteRayArtin_apply,
      curveFiniteRaySplit_map]
    exact congrArg (Int.cast : ℤ → ZMod i.modulus)
      (curveDegreeCoordinate_mul c a).symm |>.trans (Int.cast_mul _ _)
  exact congrFun he g

/-- The arithmetic degree transported to the finite limit. -/
def curveRayProfiniteDegree : (S).inverseLimit →ₜ+ ZHat where
  toAddMonoidHom := (δ).comp (curveArithmeticRayEquiv c z).symm.toAddMonoidHom
  continuous_toFun := (show Continuous (δ) from (profiniteDegree c z).continuous).comp
    (curveArithmeticRayEquiv c z).symm.continuous

theorem zHatReduction_curveRayProfiniteDegree (i : CurveRayIndex) (b : (S).inverseLimit) :
    zHatReduction i.modulus i.pos (curveRayProfiniteDegree c z b) =
      (curveFiniteRaySplit c i ((S).projection i b)).2 * (curveDegree c u₀ : ZMod i.modulus) := by
  obtain ⟨g, rfl⟩ := (curveArithmeticRayEquiv c z).surjective b
  change zHatReduction i.modulus i.pos
    ((δ) ((curveArithmeticRayEquiv c z).symm (curveArithmeticRayEquiv c z g))) = _
  rw [ContinuousAddEquiv.symm_apply_apply, curveArithmeticRayEquiv_projection,
    zHatReduction_curveFiniteRayArtin]

/-- The obstruction to obtaining a common integral ray representative. -/
def curveRayObstruction :
    (S).inverseLimit →+ ZHat ⧸ (Int.castRingHom ZHat).toAddMonoidHom.range :=
  degreeModInt.comp (curveRayProfiniteDegree c z).toAddMonoidHom

theorem curveRayObstruction_surjective : Function.Surjective (curveRayObstruction c z) :=
  (curve_geometricSequence c z).surjective.comp (curveArithmeticRayEquiv c z).symm.surjective

theorem curveRayCompletionMap_exact :
    Function.Exact (curveRayCompletionMap c) (curveRayObstruction c z) := by
  intro b
  change degreeObstruction c z ((curveArithmeticRayEquiv c z).symm b) = 0 ↔ _
  rw [(curve_geometricSequence c z).exact]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨curveRayLimitEquiv c (curveEquiv c a), ?_⟩
    rw [curveRayCompletionMap_artin c z, curveEquiv_reciprocity, ha,
      ContinuousAddEquiv.apply_symm_apply]
  rintro ⟨a, rfl⟩
  obtain ⟨x, rfl⟩ := (curveRayLimitEquiv c).surjective a
  obtain ⟨y, rfl⟩ := (curveEquiv c).surjective x
  refine ⟨y, ?_⟩
  rw [curveRayCompletionMap_artin c z, curveEquiv_reciprocity,
    ContinuousAddEquiv.symm_apply_apply]

/-- An element of the double limit comes from the full ray limit
exactly when its original profinite degree is integral. -/
theorem mem_range_curveRayCompletionMap_iff (b : (S).inverseLimit) :
    b ∈ Set.range (curveRayCompletionMap c) ↔
      ∃ n : ℤ, (n : ZHat) = curveRayProfiniteDegree c z b := by
  rw [← curveRayCompletionMap_exact c z b, ← degreeModInt_eq_zero_iff]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend
