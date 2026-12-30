/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.Elements
import Nyll.EtaleFundamentalGroups.Frobenius.Density
import Nyll.EtaleFundamentalGroups.GeometricFiber.AffineFieldSource

/-! # Triviality of Frobenius on a finite étale fibre -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {z : Spec (.of Ω) ⟶ X} {F : Type u} [Field F] [Finite F] {x : Spec (.of F) ⟶ X}

/-- Trivial action on the whole fibre amounts to a Frobenius equation
for all geometric lifts. No connectedness of the cover is needed. -/
theorem IsFieldFrobenius.exists_all_fixed_iff {g : π₁ᵉᵗ(z)} (h : IsFieldFrobenius z x g)
    {Y : Scheme.{u}} (p : Y ⟶ X) [IsFiniteEtale p] :
    let := Fintype.ofFinite F
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (_ : IsSepClosure F L)
      (_ : IsSepClosed L),
    (∀ a : (fiber z).obj (FiniteEtale.mk p), g • a = a) ↔
      ∀ y : Spec (.of L) ⟶ Y, y ≫ p = ξ F L ≫ x →
        Spec.map (CommRingCat.ofHom
          (FiniteField.frobeniusAlgEquivOfAlgebraic F L).toRingHom) ≫ y = y := by
  intro fin
  obtain ⟨L, _, _, _, _, t, rfl⟩ := h
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  let W := FiniteEtale.mk p
  let b := ξ F L ≫ x
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F L
  let d := fieldSourceAbsoluteGaloisHom F L x σ
  have he (w : (fiber b).obj W) :
      (fiberObjEquivHom b W (d • w)).left =
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (fiberObjEquivHom b W w).left := by
    change (fiberObjEquivHom (ξ F L ≫ x) W
      ((fieldSourceAbsoluteGaloisHom F L x σ).asIso.hom.app W w)).left = _
    rw [fieldSourceAbsoluteGaloisHom_apply_toAut, fundamentalGroupHom_field_fiberLift]
    rfl
  change (∀ a : (fiber z).obj W, t.conjAut d • a = a) ↔ _
  constructor
  · intro ha y hy
    let v : Over.mk b ⟶ W.toComma := Over.homMk y hy
    let w := (fiberObjEquivHom b W).symm v
    have hw : d • w = w := (ConcreteCategory.bijective_of_isIso (t.hom.app W)).injective
      ((conjAut_smul_fiber t d w).symm.trans (ha _))
    have hd := he w
    rw [hw, show fiberObjEquivHom b W w = v from Equiv.apply_symm_apply _ _] at hd
    exact hd.symm
  · intro hy a
    obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso (t.hom.app W)).surjective a
    rw [conjAut_smul_fiber]
    apply congrArg (t.hom.app W)
    apply (fiberObjEquivHom b W).injective
    apply Over.OverMorphism.ext
    exact (he w).trans (hy _ (Over.w _))

end AlgebraicGeometry.FiniteEtale
