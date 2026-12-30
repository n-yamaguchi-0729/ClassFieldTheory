/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataSplitFibre
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClassicalNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RadicalCurve
public import Nyll.EtaleFundamentalGroups.Inertia.BoundaryRadical
public import Nyll.SchemeTheory.Morphisms.EtaleSquare
import Nyll.SchemeTheory.Morphisms.SmoothCurveCompletion
import Nyll.SchemeTheory.Morphisms.SmoothCurve

/-! # Unramified fibre labels after extracting boundary roots -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

attribute [local instance] IsVariety.toIsIntegral

open EtaleFundamentalGroups.Inertia AlgebraicGeometry.FiniteEtale

/-- A pushforward of idèle classes gives the pullback of a label. -/
def CurveLabel.pull {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    {d : Y ⟶ Spec (.of k)} [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (i : X ⟶ Y) [LocallyOfFiniteType i] (hi : i ≫ d = c)
    {D : SplittingRule Y} (L : CurveLabel d D) : CurveLabel c (D.pull i) where
  Values := L.Values
  label := L.label.comp (curvePush c d i hi)
  continuous := L.continuous.comp (continuous_curvePush c d i hi)
  test x n := by
    rw [SplittingRule.after_pull, L.test, AddMonoidHom.comp_apply,
      ← curveEquiv_mapClasses, Wiesend.mapClasses_fieldClass]

variable {E : Type u} [Field E] [Finite E]
    {X S A Y D C : Scheme.{u}}
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {P : SplittingRule A} (H : AbelianDatum (j ≫ f ≫ r) P)
    {n : ℕ} (hn : IsUnit (n : Γ(S, ⊤))) (hpow : P.Exponent n)

include H hn hpow in
theorem AbelianDatum.rooted_label (w : Spec (.of E) ⟶ S) [IsIntegral D]
    (q : D ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 q] [IsProper q]
    (b : D ⟶ X) (sq : IsPullback b q f w)
    (a : Y ⟶ A) [IsFinite a] (o : Y ⟶ D) [IsOpenImmersion o] (so : IsPullback a o j b)
    [IsCurve E (o ≫ q)] [SmoothOfRelativeDimension 1 (o ≫ q)]
    (c : C ⟶ Spec (.of E)) [IsCurve E c] [SmoothOfRelativeDimension 1 c]
    (t : C ⟶ A) [LocallyOfFiniteType t] (i : C ⟶ Y) [Etale i] (hi : i ≫ a = t)
    (he : i ≫ o ≫ q = c) (hr : BoundaryRoots f j (t ≫ j) n) :
    ∃ L : CurveLabel c (P.pull t), curveUnits c ≤ L.label.ker := by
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
  obtain ⟨L⟩ := H.vertical_label (o ≫ q) a
  rw [← SplittingRule.pull_comp]
  refine ⟨L.pull c i he, ?_⟩
  exact curveUnits_le_ker_of_parameter_roots c d l hl _ q o i he g hgl
    isAddTorsion_of_finite L.label L.continuous hn' (L.bound (SplittingRule.Exponent.pull hpow a))
    (fun x hx => parameter_root_of_boundary_roots f j q b sq d g l hn0 hroot x
      (by rw [preimage_range_of_isPullback j so] at hx; exact hx))

variable [GeometricallyConnected f] {B V Z : Scheme.{u}}
    (b : B ⟶ S) (g : Z ⟶ B) (l : V ⟶ Z)
    (e : V ⟶ A) [LocallyOfFiniteType e]

include H hn hpow in
theorem AbelianDatum.fibre_of_roots
    (et : EtaleSquare e (l ≫ g) (j ≫ f) b) (hr : BoundaryRoots f j (e ≫ j) n)
    (w : Spec (.of E) ⟶ B) : FibreLabel g l (P.pull e) w 1 := by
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
  rw [SplittingRule.pull_comp]
  simp only [one_smul]
  exact H.rooted_label r f j hn hpow y
    d m (.of_hasPullback _ _) v u (.of_hasPullback _ _) c x t ht' hu hr'

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
