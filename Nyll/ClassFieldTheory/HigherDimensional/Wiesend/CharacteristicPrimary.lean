/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenInduction
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.VerticalPrimary
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameReciprocity

/-! # Tame characters primary at the characteristic -/

public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    [IsSeparated p] {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]

/-- In arbitrary dimension, with no hypothesis on a fibration, every
tame characteristic-primary character can be interpolated on the
étale fundamental group. The target and the exponent can be infinite. -/
theorem interpolates_of_tame_characteristic (ht : IsAddTorsion T)
    (θ : Classes p →+ T) (hθ : Continuous θ) (hw : wildSubgroup p ≤ θ.ker)
    (hp : ∀ a, ∃ m : ℕ, ringChar k ^ m • θ a = 0) : Interpolates p θ (𝟙 X) := by
  apply OpenFamilyStep.interpolates p ht θ hθ
  intro n _ S Y A _ _ _ r _ _ _ f _ _ _ j _ _ s hs a ha hσ
  have : Smooth r := SmoothOfRelativeDimension.smooth n r
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let q := j ≫ f ≫ r
  have : LocallyOfFiniteType (a ≫ p) := by rw [ha]; infer_instance
  have := LocallyOfFiniteType.of_comp this
  let ψ := θ.comp (mapClasses q p a ha)
  have hc : Continuous ψ := hθ.comp (continuous_mapClasses _ _ _ _)
  have hu : wildSubgroup q ≤ ψ.ker :=
    fun _ hx => hw (wildSubgroup_le_comap_mapClasses q p a ha hx)
  have hv : ∀ b, ∃ m : ℕ, ringChar k ^ m • ψ b = 0 := fun b => hp (mapClasses q p a ha b)
  apply interpolates_of_mapClasses p q a ha ht θ hθ
  apply etaleTrivial_of_vertical_primary r f j s hs ht ψ hc
    (verticalUnits_of_primary q ψ hc hu hv (j ≫ f)) _ (CharP.prime_ringChar k) hv
  intro F _ _ w
  unfold ψ
  rw [AddMonoidHom.comp_apply, mapClasses_fieldClass]
  exact hσ w

variable (z : Spec (.of Ω) ⟶ X) (φ : TameClasses p →+ T)

/-- An interpolation on the full fundamental group of a character of
tame classes descends through the closed wild subgroup. -/
theorem tame_extension_of_interpolates
    (h : Interpolates p (φ.comp (tameQuotient p)) (𝟙 X)) :
    ∃! ψ : Additive (TameAbelian p z) →+ T,
      Continuous ψ ∧ ψ.comp (tameReciprocity p z) = φ := by
  have hc : Continuous (φ.comp (tameQuotient p)) :=
    (continuous_of_discreteTopology (f := φ)).comp (continuous_tameQuotient p)
  obtain ⟨ψ, ⟨hψ, he⟩, _⟩ := h.extension hc z
  have hk : wildMonodromy p z ≤ ψ.ker := by
    rw [wildMonodromy_eq]
    apply AddSubgroup.topologicalClosure_minimal
    · rintro _ ⟨a, ha, rfl⟩
      change ψ.comp (reciprocity p z) a = 0
      rw [he, AddMonoidHom.comp_apply,
        show tameQuotient p a = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ha, map_zero]
    · exact isClosed_singleton.preimage hψ
  let v := QuotientGroup.lift (AddSubgroup.toSubgroup' (wildMonodromy p z))
    ψ.toMultiplicativeRight (fun _ ha => hk ha)
  have hv : Continuous v := continuous_coinduced_dom.2 hψ
  refine ⟨v.toAdditiveLeft, ⟨hv, ?_⟩, ?_⟩
  · apply AddMonoidHom.ext
    intro b
    obtain ⟨a, rfl⟩ := surjective_tameQuotient p b
    exact DFunLike.congr_fun he a
  · rintro χ ⟨hc', hχ⟩
    apply DFunLike.coe_injective
    apply (dense_tameReciprocity p z).equalizer hc' hv
    funext b
    obtain ⟨a, rfl⟩ := surjective_tameQuotient p b
    exact (DFunLike.congr_fun hχ _).trans (DFunLike.congr_fun he a).symm

/-- Unique extension on the tame group for arbitrary discrete
characteristic-primary torsion targets. -/
theorem tame_characteristic_extension (ht : IsAddTorsion T)
    (hp : ∀ a, ∃ m : ℕ, ringChar k ^ m • φ a = 0) :
    ∃! ψ : Additive (TameAbelian p z) →+ T,
      Continuous ψ ∧ ψ.comp (tameReciprocity p z) = φ := by
  apply tame_extension_of_interpolates p z φ
  refine interpolates_of_tame_characteristic p ht (φ.comp (tameQuotient p))
    ((continuous_of_discreteTopology (f := φ)).comp (continuous_tameQuotient p)) ?_
    (fun a => hp (tameQuotient p a))
  intro a ha
  change φ (tameQuotient p a) = 0
  rw [show tameQuotient p a = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ha, map_zero]

end HigherDimensionalClassFieldTheory.Wiesend
