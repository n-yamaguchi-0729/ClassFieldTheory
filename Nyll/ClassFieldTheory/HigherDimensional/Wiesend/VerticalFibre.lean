/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenFibre
import Nyll.SchemeTheory.Morphisms.ClosedImmersionLift
import Nyll.SchemeTheory.Morphisms.SmoothCurve
import Nyll.SchemeTheory.Descent.SmoothTwist

/-! # Testing unramifiedness on the actual closed fibres -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k E : Type u} [Field k] [Finite k] [Field E] [Finite E] {A X S C D : Scheme.{u}}
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]

/-- Restricting along a composite through a curve is computed by the
pushforward of idèle classes of curves. -/
theorem restrictCurve_curvePush (p : A ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (θ : Classes p →+ T) (hθ : Continuous θ)
    (c : C ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (d : D ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (e : C ⟶ D) [LocallyOfFiniteType e] (he : e ≫ d = c)
    (a : D ⟶ A) [LocallyOfFiniteType a] (ha : a ≫ p = d) :
    (restrictCurve p θ d a ha).comp (curvePush c d e he) =
      restrictCurve p θ c (e ≫ a) (by rw [Category.assoc, ha, he]) := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have := LocallyOfFiniteType.jacobsonSpace d
  refine curve_hom_ext c ?_ ?_ ?_
  · exact (continuous_restrictCurve p θ hθ d a ha).comp (continuous_curvePush c d e he)
  · exact continuous_restrictCurve p θ hθ _ _ _
  intro b
  rw [AddMonoidHom.comp_apply, curvePush_cycles, ← curveEquiv_cycles, ← curveEquiv_cycles]
  change θ (mapClasses d p a ha ((curveEquiv d).symm _)) =
    θ (mapClasses c p (e ≫ a) _ ((curveEquiv c).symm _))
  rw [ContinuousAddEquiv.symm_apply_apply, ContinuousAddEquiv.symm_apply_apply,
    mapClasses_cycles, mapClasses_cycles, ZeroCycle.push_comp, AddMonoidHom.comp_apply]

variable (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]

/-- View a nonempty open fibre and its smooth completion as curves
over the original finite field. -/
theorem exists_open_curve_fibre [Nonempty C] (w : Spec (.of E) ⟶ S)
    (t : C ⟶ A) (u : C ⟶ Spec (.of E)) (h : t ≫ j ≫ f = u ≫ w) :
    ∃ (Y V : Scheme.{u}) (q : Y ⟶ Spec (.of E)) (i : Y ⟶ X)
        (a : V ⟶ A) (l : V ⟶ Y) (e : C ⟶ V),
      IsIntegral Y ∧ SmoothOfRelativeDimension 1 q ∧ IsPullback i q f w ∧
      IsFinite i ∧ IsProper (i ≫ f ≫ r) ∧ IsCurve k (i ≫ f ≫ r) ∧
      SmoothOfRelativeDimension 1 (i ≫ f ≫ r) ∧
      IsFinite a ∧ IsOpenImmersion l ∧ IsPullback a l j i ∧
      IsCurve k (a ≫ j ≫ f ≫ r) ∧ SmoothOfRelativeDimension 1 (a ≫ j ≫ f ≫ r) ∧
      e ≫ a = t ∧ e ≫ l ≫ q = u := by
  let Y := pullback f w
  let q := pullback.snd f w
  let i := pullback.fst f w
  let a := pullback.fst j i
  let l := pullback.snd j i
  let b := pullback.lift (t ≫ j) u ((Category.assoc ..).trans h) (f := f) (g := w)
  let e := pullback.lift t b (f := j) (g := i) (pullback.lift_fst _ _ _).symm
  have := ZeroCycle.isFinite_fieldPoint r w
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := Smooth.geometricallyIntegral_of_geometricallyConnected f
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : SmoothOfRelativeDimension 1 (i ≫ f ≫ r) := by
    let : Algebra k E := (Spec.preimage (w ≫ r)).hom.toAlgebra
    have he : Spec.algebraMap k E = w ≫ r := Spec.map_preimage _
    rw [← Category.assoc, show i ≫ f = q ≫ w from pullback.condition, Category.assoc, ← he]
    have := SemilinearDescent.etale_constants k E
    exact smoothOfRelativeDimension_comp 1 0 _ _
  have : Nonempty ↥(pullback j i) := Nonempty.map e inferInstance
  have := isIntegral_of_isOpenImmersion l
  have := test_isCurve (f ≫ r) i
  have : IsProper (i ≫ f ≫ r) := by
    rw [← Category.assoc, show i ≫ f = q ≫ w from pullback.condition, Category.assoc]
    have := ZeroCycle.isFinite_fieldPoint (𝟙 (Spec (.of k))) (w ≫ r)
    infer_instance
  have hl : l ≫ i ≫ f ≫ r = a ≫ j ≫ f ≫ r := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc]
  have : SmoothOfRelativeDimension 1 (a ≫ j ≫ f ≫ r) := by
    rw [← hl]
    exact smoothOfRelativeDimension_comp 0 1 _ _
  have := test_isCurve (j ≫ f ≫ r) a
  refine ⟨Y, _, q, i, a, l, e, inferInstance, inferInstance, .of_hasPullback _ _,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, .of_hasPullback _ _, inferInstance, inferInstance,
    pullback.lift_fst _ _ _, ?_⟩
  rw [← Category.assoc, show e ≫ l = b from pullback.lift_snd _ _ _]
  exact pullback.lift_snd _ _ _

/-- The actual fibres over closed points test all smooth curves whose
image in the base is a point, even for inseparable maps of curves. -/
theorem verticalUnits_of_fibres (θ : Classes (j ≫ f ≫ r) →+ T) (hθ : Continuous θ)
    (h : ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
      FibreUnits r f j θ w) :
    VerticalUnits (j ≫ f ≫ r) θ (j ≫ f) := by
  intro C c _ _ t _ ht hs
  have : IsIntegral C := inferInstance
  have := LocallyOfFiniteType.jacobsonSpace c
  have := LocallyOfFiniteType.jacobsonSpace r
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := C))
    isClosed_univ.isLocallyClosed
  let y := (t ≫ j ≫ f).onClosedPoints ⟨x, hx⟩
  let w := S.fromSpecResidueField y.val
  have : Finite (S.residueField y.val) := r.finite_residueField_of_closed y
  have : IsClosedImmersion w := isClosed_singleton_iff_isClosedImmersion.mp y.property
  have hr : Set.range (t ≫ j ≫ f) ⊆ Set.range w := by
    rw [show Set.range w = {y.val} from S.range_fromSpecResidueField _]
    exact fun _ hb => hs hb (Set.mem_range_self x)
  obtain ⟨u, hu⟩ := IsClosedImmersion.exists_lift_of_isReduced_of_range_subset w _ hr
  obtain ⟨Y, V, q, i, a, l, e, _, _, sq, _, _, _, _, _, _, sl, _, _, he, _⟩ :=
    exists_open_curve_fibre (E := S.residueField y.val) r f j w t u hu.symm
  have hu' := h (F := S.residueField y.val) w q i sq a l sl
  have : LocallyOfFiniteType (e ≫ a) := he.symm ▸ inferInstanceAs (LocallyOfFiniteType t)
  have := LocallyOfFiniteType.of_comp this
  have hc : e ≫ a ≫ j ≫ f ≫ r = c := by rw [← Category.assoc, he, ht]
  have he' := restrictCurve_curvePush (j ≫ f ≫ r) θ hθ c (a ≫ j ≫ f ≫ r) e hc a rfl
  subst t
  rw [← he']
  intro b hb
  exact hu' (curveUnits_le_comap_curvePush c (a ≫ j ≫ f ≫ r) e hc hb)

end HigherDimensionalClassFieldTheory.Wiesend
