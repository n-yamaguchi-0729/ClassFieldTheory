/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TestCharacter
public import Nyll.EtaleFundamentalGroups.Frobenius.Smooth
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FrobeniusStabilizer
import Nyll.SchemeTheory.Descent.SmoothTwist

/-! # Characters on the arithmetic fibres of a pointed curve family -/

public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k E : Type u} [Field k] [Finite k] [Field E] [Finite E]
    {X S : Scheme.{u}} (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 S)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) [QuasiCompact r] (θ : Classes (f ≫ r) →+ T) (hθ : Continuous θ)
    (hσ : ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
      θ (fieldClass (f ≫ r) (w ≫ s)) = 0)

include hs ht hθ hσ in
/-- Restrict a continuous character to the fibre through a given point.
The point and the section both lift over its field of definition. The
character on the fibre takes its values in the original character image. -/
theorem exists_fibre_character (t : Spec (.of E) ⟶ X) :
    let z := ξ E (AlgebraicClosure E)
    let w := t ≫ f
    ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (q : Y ⟶ Spec (.of E))
      (_ : IsProper q) (_ : SmoothOfRelativeDimension 1 q)
      (_ : GeometricallyConnected q) (i : Y ⟶ X) (u x : Spec (.of E) ⟶ Y)
      (χ : π₁ᵉᵗ(z ≫ u) →ₜ* Multiplicative T) (a : π₁ᵉᵗ(z ≫ u)),
      IsPullback i q f w ∧ u ≫ q = 𝟙 _ ∧ u ≫ i = w ≫ s ∧ x ≫ i = t ∧
      χ.comp (fundamentalGroupHom u z) = 1 ∧
      (∀ g, ∃ b, (χ g).toAdd = θ b) ∧ IsFieldFrobenius (z ≫ u) x a ∧
      (χ a).toAdd = θ (fieldClass (f ≫ r) t) := by
  intro z w
  let Y := Limits.pullback f w
  let q := Limits.pullback.snd f w
  let i := Limits.pullback.fst f w
  let u := Limits.pullback.lift (w ≫ s) (𝟙 _) (f := f) (g := w)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  let x := Limits.pullback.lift t (𝟙 _) (f := f) (g := w) (Category.id_comp _).symm
  have hu : u ≫ i = w ≫ s := Limits.pullback.lift_fst _ _ _
  have hx : x ≫ i = t := Limits.pullback.lift_fst _ _ _
  have := ZeroCycle.isFinite_fieldPoint r w
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := Smooth.geometricallyIntegral_of_geometricallyConnected f
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : SmoothOfRelativeDimension 1 (i ≫ f ≫ r) := by
    let : Algebra k E := (Spec.preimage (w ≫ r)).hom.toAlgebra
    have he : Spec.algebraMap k E = w ≫ r := Spec.map_preimage _
    rw [← Category.assoc, show i ≫ f = q ≫ w from Limits.pullback.condition, Category.assoc, ← he]
    have := SemilinearDescent.etale_constants k E
    exact smoothOfRelativeDimension_comp 1 0 _ _
  obtain ⟨χ, he⟩ := exists_testCharacter (f ≫ r) ht θ hθ i (z ≫ u)
  obtain ⟨a, ha⟩ := exists_fieldFrobenius (z ≫ u) x
  refine ⟨Y, inferInstance, q, inferInstance, inferInstance, inferInstance, i, u, x,
    χ, a, .of_hasPullback _ _, Limits.pullback.lift_snd _ _ _, hu, hx,
    comp_eq_one_of_fieldFrobenius u _ χ ?_, ?_, ha, ?_⟩
  · intro g hg
    rw [he u g hg, hu, hσ]
    rfl
  · intro g
    obtain ⟨b, ⟨F, _, _, v, hv⟩, hb⟩ :=
      (dense_fieldFrobeniusElements_smooth q (z ≫ u)).exists_mem_open
        ((isOpen_discrete ({χ g} : Set (Multiplicative T))).preimage χ.continuous) ⟨g, rfl⟩
    change χ b = χ g at hb
    rw [← hb, he v b hv]
    exact ⟨_, rfl⟩
  · rw [he x a ha, hx]
    rfl

end HigherDimensionalClassFieldTheory.Wiesend
