/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Interpolation
public import Nyll.EtaleFundamentalGroups.Frobenius.Smooth
public import Nyll.SchemeTheory.Morphisms.FrobeniusIteration
import Nyll.ProCGroups.Abelian.TopologicalAbelianization

/-! # Invariance under precomposition with powers of Frobenius -/

public section

universe u v

open ProCGroups.Abelian CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k E Ω : Type u} [Field k] [Fintype k] [Field E] [Finite E] [Field Ω] [IsSepClosed Ω]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsSeparated p]

omit [Fintype k] in
private theorem fieldClass_specEnd [Finite k] (x : Spec (.of E) ⟶ X)
    (a : Spec (.of E) ⟶ Spec (.of E)) :
    fieldClass p (a ≫ x) = fieldClass p x := by
  have : IsIso a := by
    let f := (Spec.preimage a).hom
    let e := RingEquiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
    have ha : Spec.map e.toCommRingCatIso.hom = a := Spec.map_preimage _
    rw [← ha]
    infer_instance
  have := LocallyOfFiniteType.jacobsonSpace p
  have := ZeroCycle.isFinite_fieldPoint p x
  have ha : ZeroCycle.fieldPoint a = ZeroCycle.spectrumPoint E := by
    rw [ZeroCycle.fieldPoint, ZeroCycle.spectrumPoint, ZeroCycle.push_point,
      Stacks.Chow.residueDegree_eq_one_of_isPreimmersion, one_smul]
    exact congrArg ZeroCycle.point (Subtype.ext (Subsingleton.elim _ _))
  change cycles p (ZeroCycle.fieldPoint (a ≫ x)) = cycles p (ZeroCycle.fieldPoint x)
  rw [ZeroCycle.fieldPoint_comp, ha]
  rfl

/-- The multiplicity of a finite-field point is invariant under Frobenius,
also when its morphism to the ambient scheme contracts a curve. -/
theorem fieldClass_frobeniusPower (q : Y ⟶ Spec (.of k)) (j : Y ⟶ X) (n : ℕ)
    (x : Spec (.of E) ⟶ Y) :
    fieldClass p (x ≫ q.frobeniusPower n ≫ j) = fieldClass p (x ≫ j) := by
  rw [← Category.assoc, ← Scheme.Hom.frobeniusPower_naturality (x ≫ q) q x, Category.assoc]
  exact fieldClass_specEnd p _ _

theorem Interpolates.of_frobeniusPower [IsIntegral Y] (q : Y ⟶ Spec (.of k)) (j : Y ⟶ X)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] {θ : Classes p →+ T} {n : ℕ}
    (h : Interpolates p θ (q.frobeniusPower n ≫ j)) : Interpolates p θ j := by
  intro L _ _ y
  obtain ⟨ψ, hc, he⟩ := h _ y
  refine ⟨ψ, hc, ?_⟩
  intro F _ _ a
  rw [he, fieldClass_frobeniusPower]

variable [IsIntegral X] [Smooth p]

omit [LocallyOfFiniteType p] in
/-- Arithmetic Frobenius powers act trivially on the arithmetic abelian
fundamental group. The proof uses only density and the point formula. -/
theorem abelian_frobeniusPower (z : Spec (.of Ω) ⟶ X) (n : ℕ)
    (g : TopologicalAbelianization π₁ᵉᵗ(z)) :
    abelianFundamentalGroupHom z (p.frobeniusPower n) z g = g := by
  let u := abelianFundamentalGroupHom z (p.frobeniusPower n) z
  let m := TopologicalAbelianization.mkₜ π₁ᵉᵗ(z)
  have he : u.comp m = m := by
    apply DFunLike.coe_injective
    apply Continuous.ext_on (dense_fieldFrobeniusElements_smooth p z)
      (ContinuousMapClass.map_continuous _) (ContinuousMapClass.map_continuous _)
    rintro a ⟨F, _, _, x, ha⟩
    change abelianFundamentalGroupHom z (p.frobeniusPower n) z
        (TopologicalAbelianization.mk _ a) =
      TopologicalAbelianization.mk _ a
    rw [ha.abelian, fieldPointFrobenius_map]
    apply Additive.ofMul.injective
    rw [← reciprocity_fieldClass p z, ← reciprocity_fieldClass p z]
    have hx := fieldClass_frobeniusPower p p (𝟙 X) n x
    rw [Category.comp_id, Category.comp_id] at hx
    rw [hx]
  obtain ⟨a, rfl⟩ := TopologicalAbelianization.surjective_mk _ g
  exact DFunLike.congr_fun he a

end HigherDimensionalClassFieldTheory.Wiesend
