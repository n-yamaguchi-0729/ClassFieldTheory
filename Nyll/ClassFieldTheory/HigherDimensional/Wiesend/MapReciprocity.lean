/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CycleMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenDetection

/-! # Reciprocity along arbitrary morphisms of varieties -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral


open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {k L M : Type u} [Field k] [Finite k] [Field L] [IsSepClosed L]
    [Field M] [IsSepClosed M] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ q = p)

theorem degree_mapClasses (a : Classes p) : degree q (mapClasses p q f hf a) = degree p a := by
  have := LocallyOfFiniteType.jacobsonSpace q
  have he : (degree q).comp (mapClasses p q f hf) = degree p := by
    apply continuous_hom_ext p ((continuous_degree q).comp (continuous_mapClasses p q f hf))
      (continuous_degree p)
    intro x
    rw [AddMonoidHom.comp_apply, mapClasses_cycles, degree_cycles, degree_cycles]
    have h := DFunLike.congr_fun (ZeroCycle.degree_push f q) (ZeroCycle.point x)
    rw [hf] at h
    exact h
  exact DFunLike.congr_fun he a

/-- Functoriality also holds for nonproper maps, including sections
whose images need not be closed curves. -/
theorem reciprocity_mapClasses [IsIntegral X] [IsIntegral Y] [IsSeparated p]
    (z : Spec (.of L) ⟶ X) (y : Spec (.of M) ⟶ Y) (a : Classes p) :
    abelianFundamentalGroupHom z f y (reciprocity p z a).toMul =
      (reciprocity q y (mapClasses p q f hf a)).toMul := by
  let u := abelianFundamentalGroupHom z f y
  have : T2Space (Additive (TopologicalAbelianization π₁ᵉᵗ(y))) :=
    (inferInstance : T2Space (TopologicalAbelianization π₁ᵉᵗ(y)))
  have he : u.toMonoidHom.toAdditive.comp (reciprocity p z) =
      (reciprocity q y).comp (mapClasses p q f hf) := by
    apply continuous_hom_ext p (u.continuous.comp (continuous_reciprocity p z))
      ((continuous_reciprocity q y).comp (continuous_mapClasses p q f hf))
    intro x
    have := p.finite_residueField_of_closed x
    rw [← fieldClass_fromSpecResidueField, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      mapClasses_fieldClass, reciprocity_fieldClass, reciprocity_fieldClass]
    exact congrArg Additive.ofMul (fieldPointFrobenius_map _ _ _ _)
  exact congrArg Additive.toMul (DFunLike.congr_fun he a)

include p in
omit [LocallyOfFiniteType p] [LocallyOfFiniteType f] in
/-- Vanishing on every Frobenius class can be tested after any
morphism, including a map with nondense image. -/
theorem vanishes_on_abelian_image [IsIntegral X] [IsIntegral Y] [Smooth p]
    (z : Spec (.of L) ⟶ X) (y : Spec (.of M) ⟶ Y)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [T2Space T]
    (ψ : Additive (TopologicalAbelianization π₁ᵉᵗ(y)) →+ T) (hc : Continuous ψ)
    (h : ∀ {F : Type u} [Field F] [Finite F] (a : Spec (.of F) ⟶ X),
      ψ (Additive.ofMul (fieldPointFrobenius y (a ≫ f))) = 0) :
    (abelianFundamentalGroupHom z f y).toMonoidHom.toAdditive.range ≤ ψ.ker := by
  let u := abelianFundamentalGroupHom z f y
  have hd := (TopologicalAbelianization.surjective_mk π₁ᵉᵗ(z)).denseRange.dense_image
    QuotientGroup.continuous_mk (dense_fieldFrobeniusElements_smooth p z)
  have he : (fun a => ψ (Additive.ofMul (u a))) = fun _ => 0 := by
    apply Continuous.ext_on hd (hc.comp u.continuous) continuous_const
    rintro _ ⟨a, ⟨E, _, _, x, ha⟩, rfl⟩
    change ψ (Additive.ofMul (abelianFundamentalGroupHom z f y
      (TopologicalAbelianization.mk _ a))) = 0
    rw [ha.abelian, fieldPointFrobenius_map, h]
  rintro _ ⟨a, rfl⟩
  exact congr_fun he a.toMul

end HigherDimensionalClassFieldTheory.Wiesend
