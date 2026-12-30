/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.MovingPoints
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FiniteEtaleCover

/-! # Descent of a character on a horizontal curve along a connected cover -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {X : Scheme.{u}} [IsIntegral X] [hX : IsNormal X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (z : Spec (.of Ω) ⟶ X) (V : FiniteEtale X) [ConnectedSpace V.left]

variable {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (φ : Classes p →+ T) (hφ : Continuous φ)

include hφ in
/-- On a horizontal normalization the extension of a character trivial
on lifted points vanishes on the full fundamental group upstairs. -/
theorem exists_horizontal_character (hd : topologicalKrullDim X ≤ 1)
    (hn : ¬ IsClosed ({p (genericPoint X)} : Set (Spec (.of (ULift.{u} ℤ)))))
    (y : Spec (.of L) ⟶ V.left)
    (hV : ∀ {F : Type u} [Field F] [Finite F] (v : Spec (.of F) ⟶ V.left),
      φ (fieldClass p (v ≫ V.hom)) = 0) :
    ∃ χ : Additive (TopologicalAbelianization π₁ᵉᵗ(z)) →+ T,
      χ.comp (reciprocity p z) = φ ∧
      ∀ b, χ (Additive.ofMul (abelianFundamentalGroupHom (Y := X) y V.hom z b)) = 0 := by
  obtain ⟨K, _, _, j, _⟩ := p.exists_horizontal_open hd hn
  obtain ⟨χ, ⟨-, he⟩, -⟩ := (arithmeticSequence_horizontal K j p z).extension φ hφ
  let f : V.left ⟶ X := V.hom
  have : IsFiniteEtale f := V.prop
  have : Surjective f := IsFiniteEtale.surjective f
  have : IsNormalIntegral X := IsNormalIntegral.of_stalks X hX.stalk_normal
  have := isConnected_of_connectedSpace_left V
  have := EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale V
  have : IsNormal V.left := isNormal_of_etale f
  have hd' := (topologicalKrullDim_eq_of_isIntegralHom_of_surjective f).le.trans hd
  have hn' : ¬ IsClosed ({(f ≫ p) (genericPoint _)} : Set (Spec (.of (ULift.{u} ℤ)))) := by
    rw [Scheme.Hom.comp_apply, genericPoint_eq_of_isDominant f]
    exact hn
  obtain ⟨M, _, _, i, _⟩ := (f ≫ p).exists_horizontal_open hd' hn'
  have h : φ.comp (push (f ≫ p) p f) = 0 := by
    refine continuous_hom_ext (f ≫ p) (hφ.comp (continuous_push (f ≫ p) p f)) continuous_const ?_
    intro x
    have := (f ≫ p).arithmetic_finite_residueField x
    rw [← fieldClass_fromSpecResidueField, AddMonoidHom.comp_apply, push_fieldClass]
    exact hV _
  refine ⟨χ, he, fun b ↦ ?_⟩
  obtain ⟨a, ha⟩ := (arithmeticSequence_horizontal M i (f ≫ p) y).surjective (Additive.ofMul b)
  change χ (Additive.ofMul (abelianFundamentalGroupHom y f z (Additive.ofMul b).toMul)) = 0
  rw [← ha, reciprocity_push (f ≫ p) p f y z]
  change χ.comp (reciprocity p z) (push (f ≫ p) p f a) = 0
  rw [he, ← AddMonoidHom.comp_apply, h]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
