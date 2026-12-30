/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ProperRelations
public import Nyll.ClassFieldTheory.HigherDimensional.IntegralProjective
public import Nyll.ClassFieldTheory.HigherDimensional.Characters.Basic

/-! # Effectivity of compatible Frobenius values on curves

Here the local data have values in a common discrete torsion group. They
are actual values, not just kernels. The target need not be finite and
there is no uniform bound on the orders in the hypotheses.
-/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory

attribute [local instance] IsVariety.toIsIntegral

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
  {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]
  {T : Type*} [AddCommGroup T] (a : closedPoints X → T)

/-- Realizability of prescribed values by a homomorphism on every
smooth curve finite over the variety. The homomorphisms need not be
continuous for the descent argument. -/
@[expose] def HasCurveValues : Prop :=
  let := LocallyOfFiniteType.jacobsonSpace p
  ∀ (Y : Scheme.{u}) (c : Y ⟶ Spec (.of k)) [IsCurve k c] [IsProper c]
    [SmoothOfRelativeDimension 1 c] (f : Y ⟶ X) [IsFinite f], f ≫ p = c →
    ∃ (L : Type u) (_ : Field L) (_ : IsSepClosed L) (y : Spec (.of L) ⟶ Y)
      (ψ : Additive (TopologicalAbelianization π₁ᵉᵗ(y)) →+ T),
      ∀ t : closedPoints Y,
        let := c.finite_residueField_of_closed t
        ψ (Additive.ofMul (closedPointFrobenius y t)) =
          f.residueDegree t.val • a (f.onClosedPoints t)

/-- A family of Frobenius values realized on every smooth proper curve
finite over the given scheme descends to its Chow group. Multiplicities
at points of the normalization are the residue degrees. -/
theorem exists_chow_of_curve_values
    (h : HasCurveValues p a) :
    ∃! χ : ChowZero p →+ T, ∀ x, χ (ChowZero.classOf p (ZeroCycle.point x)) = a x := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have hker : properCurveRelations p ≤ (ZeroCycle.lift a).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨Y, c, hY, hp, hs, f, hf, he, g, hg, rfl⟩
    obtain ⟨L, _, _, y, ψ, hψ⟩ := h Y c f he
    have hcomp : (ZeroCycle.lift a).comp (ZeroCycle.push f) = ψ.comp (artin c y) := by
      apply ZeroCycle.hom_ext
      intro t
      rw [AddMonoidHom.comp_apply, ZeroCycle.push_point, map_nsmul, ZeroCycle.lift_point,
        AddMonoidHom.comp_apply, artin_point]
      exact (hψ t).symm
    change (ZeroCycle.lift a).comp (ZeroCycle.push f) (ZeroCycle.principal c g) = 0
    rw [hcomp, AddMonoidHom.comp_apply, Curves.artin_principal_of_smooth c y hg, map_zero]
  let b := QuotientAddGroup.lift _ (ZeroCycle.lift a) hker
  let χ := b.comp (properClassEquivChow p).symm.toAddMonoidHom
  have hχ (x : closedPoints X) : χ (ChowZero.classOf p (ZeroCycle.point x)) = a x := by
    change b ((properClassEquivChow p).symm (ChowZero.classOf p _)) = _
    rw [← properClassEquivChow_mk, AddEquiv.symm_apply_apply]
    exact ZeroCycle.lift_point _ _
  exact ⟨χ, hχ, fun φ hφ ↦ ChowZero.hom_ext p fun x ↦ (hφ x).trans (hχ x).symm⟩

variable [IsIntegral X] [Smooth p] (hp : IsProjectiveMorphism p) (z : Spec (.of Ω) ⟶ X)

local notation "G" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))

include hp in
/-- On a smooth projective variety the curve test gives a unique global
continuous character. In particular all the prescribed values together
generate a finite group, even for an infinite torsion target. -/
theorem existsUnique_of_curve_values (ht : IsAddTorsion T)
    (h : HasCurveValues p a) :
    let _ : TopologicalSpace T := ⊥
    ∃! ψ : G →ₜ+ T, ∀ x : closedPoints X,
      let := p.finite_residueField_of_closed x
      ψ (Additive.ofMul (closedPointFrobenius z x)) = a x := by
  intro τ
  have : DiscreteTopology T := ⟨rfl⟩
  obtain ⟨χ, hχ, _⟩ := exists_chow_of_curve_values p a h
  have hc := isClassFieldTheory_integral p hp z
  have := hc.finite
  have := finite_range_of_torsion_values (ChowZero.degree p) χ (fun x ↦ ht (χ x))
  obtain ⟨ψ, hψ⟩ := exists_continuous_factor_of_completion
    (reciprocity p z) hc.completionEquiv hc.completionEquiv_apply χ
  refine ⟨ψ, ?_, ?_⟩
  · intro x fin
    rw [← reciprocity_point p z x]
    exact (DFunLike.congr_fun hψ _).trans (hχ x)
  · intro φ hφ
    have he : φ.toAddMonoidHom.comp (reciprocity p z) = χ := by
      apply ChowZero.hom_ext p
      intro x
      rw [AddMonoidHom.comp_apply, reciprocity_point, hχ]
      exact hφ x
    have hd : DenseRange (reciprocity p z) := hc.dense
    apply DFunLike.ext'
    exact hd.equalizer φ.continuous ψ.continuous
      (funext fun b ↦ DFunLike.congr_fun (he.trans hψ.symm) b)

end HigherDimensionalClassFieldTheory
