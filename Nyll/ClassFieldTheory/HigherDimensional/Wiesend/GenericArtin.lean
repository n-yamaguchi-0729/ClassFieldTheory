/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveMap
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality

/-! # Generic-field evaluation of curve reciprocity and its pushforward -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve LocalClassFieldTheory ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

local notation "F" => X.functionField
local notation "Ω" => SeparableClosure F
local notation "p" => X.fromSpecStalk (genericPoint X)
local notation "η" => (ξ F Ω ≫ p)

/-- At the generic geometric point the change of base point is trivial. -/
theorem genericAbelianProjection_mk (σ : Gal(Ω/F)) :
    genericAbelianProjection η (TopologicalAbelianization.mk _ σ) =
      TopologicalAbelianization.mk _ (fieldSourceAbsoluteGaloisHom F Ω p σ) := by
  change abelianBasePoint η η (TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom F Ω p)
    (TopologicalAbelianization.mk _ σ)) = _
  rw [TopologicalAbelianization.map_apply_mk, abelianBasePoint_mk η η (Iso.refl _)]
  rfl

/-- After mapping to a target, the original field still computes the
generic Artin element. This also applies to compactification maps. -/
theorem genericAbelianProjection_map (j : X ⟶ Y) (g : localAbsoluteAbelianProfinite F) :
    abelianFundamentalGroupHom η j (ξ F Ω ≫ p ≫ j) (genericAbelianProjection η g) =
      TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom F Ω (p ≫ j)) g := by
  obtain ⟨σ, rfl⟩ := TopologicalAbelianization.surjective_mk _ g
  have h := Category.assoc (ξ F Ω) p j
  rw [genericAbelianProjection_mk, abelianFundamentalGroupHom_mk _ _ _
    (eqToIso (congrArg fiber h)), TopologicalAbelianization.map_apply_mk]
  exact congrArg (TopologicalAbelianization.mk _)
    (fieldSourceAbsoluteGaloisHom_naturality F F Ω j p (p ≫ j) h σ)

variable (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

/-- The unique continuous curve map used in the presentation is
computed on all idèles by absolute reciprocity. -/
theorem curveArtin_ideleClass {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ X) :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
      [HasPrincipalDivisors k F] (a : FunctionField.IdeleClassGroup k F),
      (curveArtin c z (Additive.ofMul (toOpenCurveClasses (closedPointPlace c) a))).toMul =
        genericAbelianProjection z (FunctionField.absoluteArtin k F a) := by
  intro base alg tower ff principal a
  obtain ⟨ρ, _, hρ, _⟩ := openCurveReciprocity_exact c z
  let ψ : CurveClasses c →+ Additive (TopologicalAbelianization π₁ᵉᵗ(z)) :=
    by nyll_kernel_exact ρ.toMonoidHom.toAdditive
  have he : curveArtin c z = ψ := by
    have hψ : Continuous ψ := by nyll_kernel_exact ρ.continuous
    have : T2Space (Additive (TopologicalAbelianization π₁ᵉᵗ(z))) :=
      (inferInstance : T2Space (TopologicalAbelianization π₁ᵉᵗ(z)))
    apply curve_hom_ext c (continuous_curveArtin c z) hψ
    intro b
    rw [curveArtin_curveCycles]
    symm
    exact DFunLike.congr_fun (curveArtin_cycles c z ψ (by
      intro x finX
      nyll_kernel_exact congrArg Additive.ofMul (openCurveReciprocity_point c z x ρ hρ))) b
  rw [he]
  nyll_kernel_exact hρ a

end HigherDimensionalClassFieldTheory.Wiesend
