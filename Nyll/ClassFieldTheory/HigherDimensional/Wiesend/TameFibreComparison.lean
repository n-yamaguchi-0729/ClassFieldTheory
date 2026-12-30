/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameCurveKernel
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameMap
public import Nyll.ProCGroups.Order.ProcyclicQuotients

/-! # The tame quotient defined by curves and the actual tame fibre functor -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve LocalClassFieldTheory ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] [Finite k] {X C : Scheme.{u}} [IsIntegral X] [IsIntegral C]
    (d : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : X ⟶ C) [IsOpenImmersion j] [IsCurve k (j ≫ d)]

local notation "F" => X.functionField
local notation "η" => X.genericExtensionMorphism (SeparableClosure F)
local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(η)
local notation "τ" => TopologicalAbelianization.map (tameProjection d j η)
local notation "m" => openSourceBoundaryModulus d j

theorem tameProjection_abelian_ker :
    (τ).toMonoidHom.ker = (wildMonodromy (j ≫ d) η).toSubgroup' := by
  let H := (wildSubgroup (j ≫ d)).map (reciprocity (j ≫ d) η)
  have he : (H : Set (Additive Π)) = {a | τ a.toMul = 1} := by
    ext g
    change (∃ a ∈ wildSubgroup (j ≫ d), reciprocity (j ≫ d) η a = g) ↔ τ g.toMul = 1
    rw [wildSubgroup_curve, curveArtin_tame_kernel]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ha, congrArg Additive.toMul (curveEquiv_reciprocity (j ≫ d) η a)⟩
    · rintro ⟨a, ha, e⟩
      refine ⟨(curveEquiv (j ≫ d)).symm a, ?_, ?_⟩
      · change curveEquiv (j ≫ d) ((curveEquiv (j ≫ d)).symm a) ∈ curveWild (j ≫ d)
        rwa [ContinuousAddEquiv.apply_symm_apply]
      · rw [← curveEquiv_reciprocity, ContinuousAddEquiv.apply_symm_apply]
        exact Additive.toMul.injective e
  have hc : IsClosed (H : Set (Additive Π)) := by
    rw [he]
    exact isClosed_eq ((τ).continuous : Continuous (fun a : Π ↦ τ a)) continuous_const
  rw [wildMonodromy_eq]
  ext g
  change τ g = 1 ↔ Additive.ofMul g ∈ closure (H : Set (Additive Π))
  rw [hc.closure_eq, he]
  rfl

/-- The geometric wild quotient is canonically homeomorphic to the
topological abelianization of the tame automorphism group. -/
def tameFibreEquiv :
    TameAbelian (j ≫ d) η ≃ₜ* TopologicalAbelianization π₁ᵗ(d, j, η) :=
  ProCGroups.ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective τ
    (TopologicalAbelianization.surjective_map_of_surjective _ (tameProjection_surjective d j η))
    (tameProjection_abelian_ker d j)

@[simp]
theorem tameFibreEquiv_toTame (g : Π) : tameFibreEquiv d j (toTame (j ≫ d) η g) = τ g :=
  ProCGroups.ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective_mk τ
    (TopologicalAbelianization.surjective_map_of_surjective _ (tameProjection_surjective d j η))
    (tameProjection_abelian_ker d j) g

end HigherDimensionalClassFieldTheory.Wiesend
