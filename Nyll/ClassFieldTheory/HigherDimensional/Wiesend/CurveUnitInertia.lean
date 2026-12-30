/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CompletionKernel
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenCurveCharacter
import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Lifting an ordinary boundary unit to generic inertia -/


public section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve LocalClassFieldTheory ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] [Finite k] {X C : Scheme.{u}}

variable (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (d : C ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : X ⟶ C) [IsOpenImmersion j] (hj : j ≫ d = c)

local notation "F" => X.functionField
local notation "Ω" => SeparableClosure F
local notation "pX" => X.fromSpecStalk (genericPoint X)
local notation "η" => (ξ F Ω ≫ pX)

include hj in
/-- An element coming from units at infinity can be represented on
the generic Galois group by an element in the actual kernel on the
proper curve, before abelianization. -/
theorem curveUnit_lift {a : CurveClasses c} (ha : a ∈ curveUnits c) :
    ∃ σ : Gal(Ω/F), fieldSourceAbsoluteGaloisHom F Ω (pX ≫ j) σ = 1 ∧
      (curveArtin c η a).toMul =
        TopologicalAbelianization.mk _ (fieldSourceAbsoluteGaloisHom F Ω pX σ) := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have := Smooth.isNormalIntegral_of_isIntegral c
  have := Smooth.isNormalIntegral_of_isIntegral d
  have hs : Function.Surjective (genericAbelianProjection η) :=
    (abelianBasePoint η η).surjective.comp
      (TopologicalAbelianization.surjective_map_of_surjective _
        (fieldSourceAbsoluteGaloisHom_surjective F Ω pX))
  obtain ⟨g, hg⟩ := hs (curveArtin c η a).toMul
  let f := fieldSourceAbsoluteGaloisHom F Ω (pX ≫ j)
  have h : g ∈ (TopologicalAbelianization.map f).toMonoidHom.ker := by
    change TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom F Ω (pX ≫ j)) g = 1
    rw [← genericAbelianProjection_map, hg, curveArtin_push c η d j hj,
      AddMonoidHom.mem_ker.mp (show a ∈ (curvePush c d j hj).ker by
        rwa [curvePush_completion_ker]), map_zero]
    rfl
  rw [TopologicalAbelianization.ker_map_of_surjective f
    (fieldSourceAbsoluteGaloisHom_surjective F Ω (pX ≫ j))] at h
  obtain ⟨σ, hσ, rfl⟩ := h
  exact ⟨σ, hσ, hg.symm.trans (genericAbelianProjection_mk σ)⟩

variable {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]

/-- Pass a bounded character to the full fundamental group without
increasing its exponent. -/
theorem exists_bounded_curve_character {L : Type u} [Field L] [IsSepClosed L]
    (z : Spec (.of L) ⟶ X) (ht : IsAddTorsion T) (φ : CurveClasses c →+ T)
    (hc : Continuous φ) {n : ℕ} (hn : ∀ a, n • φ a = 0) :
    ∃ χ : TopologicalAbelianization π₁ᵉᵗ(z) →ₜ* Multiplicative T,
      (∀ g, χ g ^ n = 1) ∧ ∀ a, (χ (curveArtin c z a).toMul).toAdd = φ a := by
  obtain ⟨ψ, ⟨hψ, he⟩, _⟩ := existsUnique_curveCharacter c z ht φ hc
  refine ⟨⟨ψ.toMultiplicativeRight, hψ⟩, fun g => Multiplicative.toAdd.injective ?_,
    fun a => DFunLike.congr_fun he a⟩
  rw [toAdd_pow]
  change n • ψ (Additive.ofMul g) = 0
  apply (dense_curveArtin c z).induction_on (p := fun t => n • ψ t = 0)
  · exact (isClosed_discrete {0}).preimage (show Continuous (fun x => n • ψ x) from
      hψ.const_smul n)
  · intro a
    rw [← AddMonoidHom.comp_apply, he, hn]

end HigherDimensionalClassFieldTheory.Wiesend
