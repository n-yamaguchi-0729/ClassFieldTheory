/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PointedCurveFibres
import Nyll.SchemeTheory.Cycles.Zero.FiniteFieldExtension

/-! # A pencil member through a finite-field-valued point -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.PointedCurveFibration

variable {k E : Type u} [Field k] [Field E] [Finite E]
    {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} (F : PointedCurveFibration p)

/-- A finite-field-valued point of the total space lifts to the corresponding
smooth proper curve, over the given field of definition. The curve has a
marked point induced by the section and is finite over the ambient scheme. -/
theorem exists_marked_field_fibre (t : Spec (.of E) ⟶ F.Y) :
    let w := t ≫ F.π
    ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (q : Y ⟶ Spec (.of E))
      (_ : IsProper q) (_ : IsCurve E q) (_ : SmoothOfRelativeDimension 1 q)
      (_ : GeometricallyConnected q) (i : Y ⟶ F.Y) (_ : IsFinite (i ≫ F.i))
      (r x : Spec (.of E) ⟶ Y),
      IsPullback i q F.π w ∧ r ≫ q = 𝟙 _ ∧ r ≫ i = w ≫ F.σ ∧ x ≫ i = t := by
  intro w
  let Y := Limits.pullback F.π w
  let q := Limits.pullback.snd F.π w
  let i := Limits.pullback.fst F.π w
  let j := i ≫ F.i
  let r := Limits.pullback.lift (w ≫ F.σ) (𝟙 _) (f := F.π) (g := w)
    (by rw [Category.assoc, F.section_comp, Category.comp_id, Category.id_comp])
  let x := Limits.pullback.lift t (𝟙 _) (f := F.π) (g := w) (Category.id_comp _).symm
  have hr : r ≫ i = w ≫ F.σ := Limits.pullback.lift_fst _ _ _
  have hx : x ≫ i = t := Limits.pullback.lift_fst _ _ _
  have : IsProper F.π := isProper_of_isProjectiveMorphism F.π F.projective
  have := F.fibres
  have := F.smooth
  have := F.connectedFibres
  have : IsProper q := inferInstanceAs (IsProper (Limits.pullback.snd F.π w))
  have : GeometricallyIntegral q :=
    inferInstanceAs (GeometricallyIntegral (Limits.pullback.snd F.π w))
  have : SmoothOfRelativeDimension 1 q :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd F.π w))
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsCurve E q := SmoothOfRelativeDimension.isCurve q
  let b := w ≫ F.toBase
  have hb : IsFinite b := by
    let : Algebra k E := (Spec.preimage b).hom.toAlgebra
    have he : Spec.map (CommRingCat.ofHom (algebraMap k E)) = b := Spec.map_preimage _
    exact he ▸ ZeroCycle.finite_specMap (k := k) E
  have hi : j ≫ p = q ≫ b := by
    change (Limits.pullback.fst F.π w ≫ F.i) ≫ p =
      Limits.pullback.snd F.π w ≫ w ≫ F.toBase
    rw [Category.assoc, F.comm, ← Category.assoc, Limits.pullback.condition, Category.assoc]
  let a := Limits.pullback.lift j q hi
  have : IsClosedImmersion a :=
    isClosedImmersion_lift_baseChange p F.toBase F.i F.π F.comm F.closed_embedding w
  have hj : IsFinite j := by
    rw [← show a ≫ Limits.pullback.fst p b = j from Limits.pullback.lift_fst _ _ _]
    infer_instance
  exact ⟨Y, inferInstance, q, inferInstance, inferInstance, inferInstance,
    inferInstanceAs (GeometricallyConnected (Limits.pullback.snd F.π w)), i, hj, r, x,
    .of_hasPullback _ _, Limits.pullback.lift_snd _ _ _, hr, hx⟩

end AlgebraicGeometry.PointedCurveFibration
