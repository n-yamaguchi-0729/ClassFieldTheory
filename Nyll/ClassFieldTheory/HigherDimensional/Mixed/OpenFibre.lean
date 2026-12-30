/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.VerticalRestriction
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveRestriction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FrobeniusStabilizer
import Nyll.SchemeTheory.Morphisms.SmoothCurve

/-! # Passing from a vertical open curve to the proper fibre -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {E : Type u} [Field E] [Finite E]
    {X S A : Scheme.{u}}
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {T : Type v} [AddCommGroup T] (θ : Classes (j ≫ f ≫ r) →+ T)

/-- On the fibre at this point the character is unramified at infinity.
One may impose this after multiplication by a fibre-dependent integer. -/
def FibreUnits (w : Spec (.of E) ⟶ S) : Prop :=
  ∀ {Y V : Scheme.{u}} (q : Y ⟶ Spec (.of E)) (i : Y ⟶ X), IsPullback i q f w →
    ∀ (a : V ⟶ A) [IsFinite a] (l : V ⟶ Y) [IsOpenImmersion l], IsPullback a l j i →
      ∀ [IsCurve E (l ≫ q)] [SmoothOfRelativeDimension 1 (l ≫ q)],
        curveUnits (l ≫ q) ≤
          (restrictCurve (j ≫ f ≫ r) θ (l ≫ q) a).ker

variable [TopologicalSpace T] [DiscreteTopology T] (ht : IsAddTorsion T)
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)

include hs ht in
/-- A point and the section on the open fibre can be compared inside
the proper fibre. The resulting character has no new values. -/
theorem exists_open_fibre_character (t : Spec (.of E) ⟶ A)
    (h : FibreUnits r f j θ ((t ≫ j) ≫ f))
    (hσ : θ (fieldClass (j ≫ f ≫ r) (((t ≫ j) ≫ f) ≫ s)) = 0) :
    let z := ξ E (AlgebraicClosure E)
    let w := (t ≫ j) ≫ f
    ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (q : Y ⟶ Spec (.of E))
      (_ : IsProper q) (_ : SmoothOfRelativeDimension 1 q)
      (_ : GeometricallyConnected q) (i : Y ⟶ X) (u x : Spec (.of E) ⟶ Y)
      (χ : π₁ᵉᵗ(z ≫ u) →ₜ* Multiplicative T) (a : π₁ᵉᵗ(z ≫ u)),
      IsPullback i q f w ∧ u ≫ q = 𝟙 _ ∧ u ≫ i = w ≫ s ≫ j ∧ x ≫ i = t ≫ j ∧
      χ.comp (fundamentalGroupHom u z) = 1 ∧
      (∀ g, ∃ b, (χ g).toAdd = θ b) ∧ IsFieldFrobenius (z ≫ u) x a ∧
      (χ a).toAdd = θ (fieldClass (j ≫ f ≫ r) t) := by
  intro z w
  let Y := Limits.pullback f w
  let q := Limits.pullback.snd f w
  let i := Limits.pullback.fst f w
  let u := Limits.pullback.lift (w ≫ s ≫ j) (𝟙 _) (f := f) (g := w)
    (by rw [Category.assoc, Category.assoc s, hs, Category.comp_id, Category.id_comp])
  let x := Limits.pullback.lift (t ≫ j) (𝟙 _) (f := f) (g := w)
    (Category.id_comp _).symm
  have hu : u ≫ i = w ≫ s ≫ j := Limits.pullback.lift_fst _ _ _
  have hx : x ≫ i = t ≫ j := Limits.pullback.lift_fst _ _ _
  have := isFinite_fieldPoint r w
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := Smooth.geometricallyIntegral_of_geometricallyConnected f
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have := SmoothOfRelativeDimension.isCurve (k := E) q
  let a := Limits.pullback.fst j i
  let l := Limits.pullback.snd j i
  let u' := Limits.pullback.lift (w ≫ s) u (f := j) (g := i)
    (by rw [Category.assoc, hu])
  let x' := Limits.pullback.lift t x (f := j) (g := i) hx.symm
  have : Nonempty ↥(Limits.pullback j i) := Nonempty.map u' inferInstance
  have := isIntegral_of_isOpenImmersion l
  have : SmoothOfRelativeDimension 1 (l ≫ q) := smoothOfRelativeDimension_comp 0 1 _ _
  have := SmoothOfRelativeDimension.isCurve (k := E) (l ≫ q)
  have hk := h q i (.of_hasPullback _ _) a l (.of_hasPullback _ _)
  obtain ⟨χ, hr, he⟩ := exists_proper_curve_character (l ≫ q) q
    l rfl ht _ hk (z ≫ u)
  obtain ⟨b, hb⟩ := exists_fieldFrobenius (z ≫ u) x
  refine ⟨Y, inferInstance, q, inferInstance, inferInstance, inferInstance, i, u, x,
    χ, b, .of_hasPullback _ _, Limits.pullback.lift_snd _ _ _, hu, hx,
    comp_eq_one_of_fieldFrobenius u _ χ ?_, ?_, hb, ?_⟩
  · intro g hg
    have hu' : u' ≫ l = u := Limits.pullback.lift_snd _ _ _
    have hu'' : u' ≫ a = w ≫ s := Limits.pullback.lift_fst _ _ _
    apply Multiplicative.toAdd.injective
    rw [he u' g (by rwa [hu']), restrictCurve_fieldClass, hu'']
    exact hσ
  · intro g
    obtain ⟨b, hb⟩ := hr g
    exact ⟨_, hb.symm⟩
  · have hx' : x' ≫ l = x := Limits.pullback.lift_snd _ _ _
    have hx'' : x' ≫ a = t := Limits.pullback.lift_fst _ _ _
    rw [he x' b (by rwa [hx']), restrictCurve_fieldClass, hx'']

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
