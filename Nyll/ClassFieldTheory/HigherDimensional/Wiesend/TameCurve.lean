/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.GeometricSequence
public import Nyll.EtaleFundamentalGroups.Tame.RayClass
public import Nyll.EtaleFundamentalGroups.Tame.ClosedPointFrobenius
public import Nyll.AlgebraicCurves.Models.FunctionFields.CurveRingEquivFunctionField
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Tame reciprocity on the complement of finitely many points

The modulus is the actual reduced boundary of the smooth compactification.
The target is the abelianization of the automorphism group of the tame
fibre functor. Arithmetic degree is measured over the full constants.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open TopologicalSpace ClassFormation ProCGroups.Abelian
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  Inertia.smoothOpenCurve

variable {k : Type u} [Field k] [Finite k]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "η" => U.genericExtensionMorphism (SeparableClosure F)
local notation "Πt" => π₁ᵗ(c, j, η)
local notation "m" => Inertia.openSourceBoundaryModulus c j

/-- The tame reciprocity map sends a ray class through absolute Artin
reciprocity and the canonical comparison with the tame fibre functor. -/
def tameCurveReciprocity :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    RayClassGroup m →* TopologicalAbelianization Πt := by
  intro base alg tower ff principal
  exact (tameRayEquiv c j).symm.toMonoidHom.comp (rayClassAbsoluteArtin m)

/-- An arbitrary local uniformizer away from the boundary maps to the
arithmetic Frobenius at that place. -/
theorem tameCurveReciprocity_uniformizer :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F]
      (v : Place k F) (hv : m v = 0) (π : v.adicCompletionˣ),
    (FunctionField.IdeleGroup.localOrder v π).toAdd = 1 →
    tameCurveReciprocity c j (QuotientGroup.mk' (rayClassSubgroup m)
      (FunctionField.IdeleClassGroup.mk (FunctionField.IdeleGroup.placeIdele v π))) =
        tameInteriorArtinFrobenius c j v hv := by
  intro base alg tower ff principal v hv π hπ
  change (tameRayEquiv c j).symm (rayClassAbsoluteArtin m _) = _
  rw [rayClassAbsoluteArtin_mk, ← arithmeticRayFrobenius_eq_artin_of_order_one m v hv π hπ]
  rfl

/-- The full exact sequence, with its canonical maps, for every choice
of rational parameter of the original function field. -/
theorem tameCurveReciprocity_exact :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    let ρ := tameCurveReciprocity c j
    let δ := TopologicalAbelianization.lift (tameArithmeticDegree c j)
    Function.Injective ρ ∧ Function.MulExact ρ (degreeDefect δ) ∧
      Function.Surjective (degreeDefect δ) ∧ Finite δ.toMonoidHom.ker ∧
      ∃ φ : (FunctionField.RayClass.degree m).ker ≃* δ.toMonoidHom.ker,
        ∀ a, (φ a).val = ρ a.val := by
  intro base alg tower ff principal ρ δ
  have := ProCGroups.totallyDisconnectedSpace_quotient_closedNormal (artinRaySubgroup m)
    (isClosed_artinRaySubgroup m)
  have : TotallyDisconnectedSpace (TopologicalAbelianization Πt) :=
    (tameRayEquiv c j).symm.toHomeomorph.totallyDisconnectedSpace
  exact geometric_sequence_of_equiv m (tameRayEquiv c j) δ (tameRayEquiv_degree c j)

/-- Kerz–Schmidt 8.3 for a smooth open curve, including curves with
extra constants. No presentation of the function field is required. -/
theorem tame_open_curve_sequence :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : IsCurveOver k F :=
      isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
        (j ≫ c) (RingEquiv.refl F) (fun _ ↦ rfl)
    ∃ (ρ : RayClassGroup m →* TopologicalAbelianization Πt)
      (δ : TopologicalAbelianization Πt →ₜ* Multiplicative ZHat),
      Function.Injective ρ ∧ Function.MulExact ρ (degreeDefect δ) ∧
      Function.Surjective (degreeDefect δ) ∧
      Finite (FunctionField.RayClass.degree m).ker ∧ Finite δ.toMonoidHom.ker ∧
      (∃ φ : (FunctionField.RayClass.degree m).ker ≃* δ.toMonoidHom.ker,
        ∀ a, (φ a).val = ρ a.val) ∧
      ∀ a, (δ (ρ a)).toAdd = ((normalizedDegree m a).toAdd : ZHat) := by
  intro base curve
  have : Smooth (j ≫ c) := SmoothOfRelativeDimension.smooth 1 _
  have := essFiniteType_functionField (j ≫ c)
  obtain ⟨alg, tower, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  obtain ⟨hi, he, hs, hfin, hφ⟩ := tameCurveReciprocity_exact c j
  refine ⟨tameCurveReciprocity c j, TopologicalAbelianization.lift (tameArithmeticDegree c j),
    hi, he, hs, finite_degreeZero m, hfin, hφ, ?_⟩
  intro a
  rw [← tameRayEquiv_degree]
  change (rayAbelianDegree m (tameRayEquiv c j ((tameRayEquiv c j).symm
    (rayClassAbsoluteArtin m a)))).toAdd = _
  rw [ContinuousMulEquiv.apply_symm_apply, rayAbelianDegree_artin]

end HigherDimensionalClassFieldTheory
