/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedDatum
public import Nyll.EtaleFundamentalGroups.CoveringData.BoundedExtension
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BoundedFibreLifts
import Nyll.SchemeTheory.Morphisms.SmoothCurve
import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral

/-! # Bounded realizations on proper fibres and lifting tests -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {E : Type u} [Field E] [Finite E]
    {X S A : Scheme.{u}}
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]


attribute [local instance] IsVariety.toIsIntegral

/-- On every presentation of a fibre the given data on its open part
extend to the complete curve without exceeding the given bound. -/
def FibreExtension (D : SplittingRule A) (w : Spec (.of E) ⟶ S) (n : ℕ) : Prop :=
  ∀ {Y V : Scheme.{u}} (q : Y ⟶ Spec (.of E)) (i : Y ⟶ X), IsPullback i q f w →
    ∀ (a : V ⟶ A) [IsFinite a] (l : V ⟶ Y) [IsOpenImmersion l], IsPullback a l j i →
      ∀ [IsCurve E q] [SmoothOfRelativeDimension 1 q] [IsProper q]
        [IsCurve E (l ≫ q)] [SmoothOfRelativeDimension 1 (l ≫ q)],
        (D.pull a).ExtendsOver l n

variable {D : SplittingRule A}

include r in
omit [QuasiCompact r] [LocallyOfFiniteType r] [QuasiCompact j] [IsProper f]
  [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] [IsOpenImmersion j] in
theorem FibreExtension.change {X' A' S' : Scheme.{u}} {f' : X' ⟶ S'} {j' : A' ⟶ X'}
    {b : S' ⟶ S} {m : X' ⟶ X} {e : A' ⟶ A}
    (hf : IsPullback m f' f b) (hj : IsPullback e j' j m)
    (w : Spec (.of E) ⟶ S') {n : ℕ} (h : FibreExtension f j D (w ≫ b) n) :
    FibreExtension f' j' (D.pull e) w n := by
  intro Y V q i sq a _ l _ sl _ _ _ _ _
  have si := sq.paste_horiz hf
  have sa := sl.paste_horiz hj
  have := isFinite_fieldPoint r (w ≫ b)
  have : IsFinite (i ≫ m) :=
    MorphismProperty.of_isPullback (P := @IsFinite) si.flip inferInstance
  have : IsFinite (a ≫ e) :=
    MorphismProperty.of_isPullback (P := @IsFinite) sa.flip inferInstance
  rw [SplittingRule.pull_comp]
  intro F _ _ z
  exact h q _ si _ l sa z

variable (D : SplittingRule A)
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)

open CategoryTheory.PreGaloisCategory

include hs r in
omit [QuasiCompact r] [LocallyOfFiniteType r] [QuasiCompact j] in
/-- Two lifts, one on the section and one at the test point, force splitting. -/
theorem splits_of_bounded_fibre_lifts [IsIntegral X]
    (ht : (D.pull s).Trivial) (t : Spec (.of E) ⟶ A) {n : ℕ}
    (h : FibreExtension f j D ((t ≫ j) ≫ f) n) (W : FiniteEtale X) [IsGalois W]
    (hw : ∀ b : GeometricPoint S,
      TrivializesBoundedQuotients ((pullback (Limits.pullback.fst f b.hom)).obj W) n)
    (hu₀ : ∃ u : Spec (.of E) ⟶ W.left, u ≫ W.hom = ((t ≫ j) ≫ f) ≫ s ≫ j)
    (hx₀ : ∃ v : Spec (.of E) ⟶ W.left, v ≫ W.hom = t ≫ j) : D.splits t := by
  let z := ξ E (AlgebraicClosure E)
  let w := (t ≫ j) ≫ f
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
  obtain ⟨Q, _, _, _, _, hn, χ, hχ⟩ :=
    h q i (.of_hasPullback _ _) a l (.of_hasPullback _ _) (z ≫ u)
  have hχu : χ.comp (fundamentalGroupHom u z) = 1 := by
    apply comp_eq_one_of_fieldFrobenius
    intro g hg
    have hu' : u' ≫ l = u := Limits.pullback.lift_snd _ _ _
    have hg' : IsFieldFrobenius (z ≫ u) (u' ≫ l) g := by rwa [hu']
    apply (hχ u' hg').mpr
    rw [SplittingRule.pull_splits, show u' ≫ a = w ≫ s from Limits.pullback.lift_fst _ _ _]
    exact ht w
  obtain ⟨γ, hγ⟩ := exists_fieldFrobenius (z ≫ u) x
  have hγ' : IsFieldFrobenius (z ≫ u) (x' ≫ l) γ := by
    rwa [show x' ≫ l = x from Limits.pullback.lift_snd _ _ _]
  have hb := bounded_frobenius_eq_one_of_lifts f W n w q i (.of_hasPullback _ _) u
    (Limits.pullback.lift_snd _ _ _) x (by rw [hu]; exact hu₀) (by rw [hx]; exact hx₀)
    hw hn χ hχu γ hγ
  have ha := (hχ x' hγ').mp hb
  rwa [SplittingRule.pull_splits, show x' ≫ a = t from Limits.pullback.lift_fst _ _ _] at ha

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
