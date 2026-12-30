/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplitFibre
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RadicalCurve
public import Nyll.EtaleFundamentalGroups.Inertia.BoundaryRadical
public import Nyll.SchemeTheory.Morphisms.EtaleSquare
import Nyll.SchemeTheory.Morphisms.SmoothCurveCompletion
import Nyll.SchemeTheory.Morphisms.SmoothCurve

/-! # Ramification of vertical characters after extracting boundary roots -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

attribute [local instance] IsVariety.toIsIntegral

open EtaleFundamentalGroups.Inertia

variable {E : Type u} [Field E] [Finite E]
    {X S A Y D C : Scheme.{u}}
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes (j ≫ f ≫ r) →+ T) (hθ : Continuous θ)
    {n : ℕ} (hn : IsUnit (n : Γ(S, ⊤))) (hpow : ∀ a, n • θ a = 0)

include ht hθ hn hpow in
/-- Over a single finite-field point, the equation pulled back to the
completed test curve supplies precisely the roots required by tame inertia. -/
theorem unramified_on_rooted_fibre (w : Spec (.of E) ⟶ S) [IsIntegral D]
    (q : D ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 q] [IsProper q]
    (b : D ⟶ X) (sq : IsPullback b q f w)
    (a : Y ⟶ A) [IsFinite a] (o : Y ⟶ D) [IsOpenImmersion o] (so : IsPullback a o j b)
    [IsCurve E (o ≫ q)] [SmoothOfRelativeDimension 1 (o ≫ q)]
    (c : C ⟶ Spec (.of E)) [IsCurve E c] [SmoothOfRelativeDimension 1 c]
    (t : C ⟶ A) [LocallyOfFiniteType t] (i : C ⟶ Y) [Etale i] (hi : i ≫ a = t)
    (he : i ≫ o ≫ q = c) (hr : BoundaryRoots f j (t ≫ j) n) :
    curveUnits c ≤ (restrictCurve (j ≫ f ≫ r) θ c t).ker := by
  have : IsIntegral C := inferInstance
  obtain ⟨Z, d, l, _, _, _, _, hl, ext⟩ := exists_smooth_curve_completion c
  obtain ⟨g, hg, hgl⟩ := ext q (i ≫ o) ((Category.assoc ..).trans he)
  have : IsProper (g ≫ q) := by rw [hg]; infer_instance
  have : IsProper g := IsProper.of_comp g q
  have hroot : BoundaryRoots f j (l ≫ g ≫ b) n := by
    rw [← Category.assoc, hgl, Category.assoc, ← so.w, ← Category.assoc, hi]
    exact hr
  have hn' := isUnit_field_of_global hn w
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ hn'.ne_zero (by rw [h, Nat.cast_zero])
  subst t
  rw [← restrictCurve_curvePush (j ≫ f ≫ r) θ c hθ (o ≫ q) i he a]
  apply curveUnits_le_ker_of_parameter_roots c d l hl _ q o i he g hgl ht _
    (continuous_restrictCurve _ _ _ _ hθ) hn'
  · intro x
    exact hpow _
  intro x hx
  rw [preimage_range_of_isPullback j so] at hx
  exact parameter_root_of_boundary_roots f j q b sq d g l hn0 hroot x hx

variable [GeometricallyConnected f] {B V Z : Scheme.{u}}
    (b : B ⟶ S) (r' : B ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r']
    [IsSeparated r'] [QuasiCompact r']
    (g : Z ⟶ B) [IsProper g] [SmoothOfRelativeDimension 1 g]
    (l : V ⟶ Z) [IsOpenImmersion l] [QuasiCompact l]
    (e : V ⟶ A) [LocallyOfFiniteType e]

include ht hθ hn hpow in
/-- Every vertical fibre of an étale chart carrying boundary roots
has unramified restriction, with no Galois assumption on the chart. -/
theorem fibreUnits_of_boundary_roots
    (et : EtaleSquare e (l ≫ g) (j ≫ f) b) (hr : BoundaryRoots f j (e ≫ j) n)
    (w : Spec (.of E) ⟶ B) :
    FibreUnits r' g l (θ.comp (mapClasses (l ≫ g ≫ r') (j ≫ f ≫ r) e)) w := by
  intro D C q i sq a _ o _ so _ _
  have : IsIntegral C := inferInstance
  have hs := so.paste_vert sq
  let y := w ≫ b
  let c := o ≫ q
  let x := a ≫ e
  have hw : x ≫ j ≫ f = c ≫ y := by
    unfold x c y
    rw [Category.assoc, et.w, ← Category.assoc a, hs.w, Category.assoc]
  let d := pullback.snd f y
  let m := pullback.fst f y
  let v := pullback.fst j m
  let u := pullback.snd j m
  let k := pullback.lift (x ≫ j) c ((Category.assoc ..).trans hw) (f := f) (g := y)
  let t := pullback.lift x k (f := j) (g := m) (pullback.lift_fst _ _ _).symm
  have ht' : t ≫ v = x := pullback.lift_fst _ _ _
  have hu : t ≫ u ≫ d = c := by
    rw [← Category.assoc, show t ≫ u = k from pullback.lift_snd _ _ _]
    exact pullback.lift_snd _ _ _
  have : Etale t := et.etale_map hs
    ((IsPullback.of_hasPullback j m).paste_vert (IsPullback.of_hasPullback f y)) t ht' hu
  have := isFinite_fieldPoint r y
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := Smooth.geometricallyIntegral_of_geometricallyConnected f
  have := GeometricallyIntegral.isIntegral_of_subsingleton d
  have : Nonempty ↥(pullback j m) := Nonempty.map t inferInstance
  have := isIntegral_of_isOpenImmersion u
  have : SmoothOfRelativeDimension 1 (u ≫ d) := smoothOfRelativeDimension_comp 0 1 _ _
  have := SmoothOfRelativeDimension.isCurve (k := E) (u ≫ d)
  have hr' : BoundaryRoots f j (x ≫ j) n := by
    unfold x
    rw [Category.assoc]
    exact hr.precomp a
  rw [restrictCurve_comp (j ≫ f ≫ r) θ (o ≫ q) hθ]
  exact unramified_on_rooted_fibre r f j ht θ hθ hn hpow y
    d m (.of_hasPullback _ _) v u (.of_hasPullback _ _) c x t ht' hu hr'

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
