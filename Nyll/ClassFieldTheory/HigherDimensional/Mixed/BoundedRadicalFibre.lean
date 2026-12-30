/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.InertiaFibres
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedFibre
public import Nyll.EtaleFundamentalGroups.CoveringData.InertiaRoots
public import Nyll.EtaleFundamentalGroups.Inertia.BoundaryRadical
public import Nyll.SchemeTheory.Morphisms.EtaleSquare
import Nyll.SchemeTheory.Morphisms.ExtendFromCurve
import Nyll.SchemeTheory.Morphisms.SmoothCurve
import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplitFibre

/-! # Extending the bounded quotient over the fibres of a rooted family -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

attribute [local instance] IsVariety.toIsIntegral

open EtaleFundamentalGroups.Inertia AlgebraicGeometry.FiniteEtale

variable {E : Type u} [Field E] [Finite E]
    {X S A Y D C : Scheme.{u}}
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [IsSeparated r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {P : SplittingRule A} {n m : ℕ} (hn : IsUnit (n : Γ(S, ⊤)))
    (H : InertiaFibres P (j ≫ f) m n)

variable [GeometricallyConnected f] {B V Z : Scheme.{u}}
    (b : B ⟶ S) (g : Z ⟶ B) (l : V ⟶ Z)
    (e : V ⟶ A)

include r H hn in
/-- An étale square over the open and roots of all the omitted parameters
produce an extension on every fibre, without increasing the bound. -/
theorem InertiaFibres.fibre_of_roots
    (et : EtaleSquare e (l ≫ g) (j ≫ f) b) (hr : BoundaryRoots f j (e ≫ j) n)
    (w : Spec (.of E) ⟶ B) : FibreExtension g l (P.pull e) w m := by
  intro D C q i sq a _ o _ so _ _ _ _ _
  have : IsIntegral C := inferInstance
  have hs := so.paste_vert sq
  let y := w ≫ b
  let c := o ≫ q
  let x := a ≫ e
  have hw : x ≫ j ≫ f = c ≫ y := by
    unfold x c y
    rw [Category.assoc, et.w, ← Category.assoc a, hs.w, Category.assoc]
  let d := pullback.snd f y
  let p₀ := pullback.fst f y
  let v := pullback.fst j p₀
  let u := pullback.snd j p₀
  let k := pullback.lift (x ≫ j) c ((Category.assoc ..).trans hw) (f := f) (g := y)
  let t := pullback.lift x k (f := j) (g := p₀) (pullback.lift_fst _ _ _).symm
  have ht' : t ≫ v = x := pullback.lift_fst _ _ _
  have hu : t ≫ u ≫ d = c := by
    rw [← Category.assoc, show t ≫ u = k from pullback.lift_snd _ _ _]
    exact pullback.lift_snd _ _ _
  have : Etale t := et.etale_map hs
    ((IsPullback.of_hasPullback j p₀).paste_vert (IsPullback.of_hasPullback f y)) t ht' hu
  have := isFinite_fieldPoint r y
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := Smooth.geometricallyIntegral_of_geometricallyConnected f
  have := GeometricallyIntegral.isIntegral_of_subsingleton d
  have : Nonempty ↥(pullback j p₀) := Nonempty.map t inferInstance
  have := isIntegral_of_isOpenImmersion u
  have : SmoothOfRelativeDimension 1 (u ≫ d) := smoothOfRelativeDimension_comp 0 1 _ _
  have := SmoothOfRelativeDimension.isCurve (k := E) (u ≫ d)
  have hr' : BoundaryRoots f j (x ≫ j) n := by
    unfold x
    rw [Category.assoc]
    exact hr.precomp a
  have := SmoothOfRelativeDimension.isCurve (k := E) d
  have : IsProperVariety E d := ⟨⟩
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have := Smooth.isNormalIntegral_of_isIntegral q
  have := IsNormalIntegral.isNormal D
  obtain ⟨z, hz, ho⟩ := extend_from_open_curve q d o (t ≫ u) ((Category.assoc ..).trans hu)
  have : IsProper (z ≫ d) := by rw [hz]; infer_instance
  have : IsProper z := IsProper.of_comp z d
  have hroot : BoundaryRoots f j (o ≫ z ≫ p₀) n := by
    rw [← Category.assoc, ho, Category.assoc, ← pullback.condition, ← Category.assoc, ht']
    exact hr'
  have hn' := isUnit_field_of_global hn y
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ hn'.ne_zero (by rw [h, Nat.cast_zero])
  have : IsFinite p₀ := inferInstance
  have : IsFinite v := inferInstance
  have : LocallyOfFiniteType v :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType v).mp ‹IsFinite v›).2
  have hv : (P.pull v).InertiaBound u m n := by
    apply H d
    rw [((IsPullback.of_hasPullback j p₀).paste_vert (IsPullback.of_hasPullback f y)).w]
    change (Set.range (y ∘ (u ≫ d))).Subsingleton
    rw [Set.range_comp]
    exact Set.Subsingleton.image Set.subsingleton_of_subsingleton _
  have : Smooth (u ≫ d) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 _
  have := Smooth.isNormalIntegral_of_isIntegral (u ≫ d)
  have := Smooth.isNormalIntegral_of_isIntegral c
  have : Smooth t := inferInstance
  have : UniversallyOpen t := inferInstance
  have : IsDominant t := ⟨t.isOpenMap.isOpen_range.dense (Set.range_nonempty t)⟩
  rw [SplittingRule.pull_comp, ← show t ≫ v = a ≫ e from ht', ← SplittingRule.pull_comp]
  intro K _ _ z'
  exact hv.extendsOver_of_roots t o z ho d q hn'
    (fun x hx => parameter_root_of_boundary_roots f j d p₀ (.of_hasPullback _ _) q z o
      hn0 hroot x (by rw [preimage_range_of_isPullback j (.of_hasPullback _ _)] at hx; exact hx)) z'

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
