/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalSections

/-! # Étale excision on field-valued points

The complement of an open immersion is tested on fields. Unique
lifting there forces compatibility on overlaps, since the diagonal of
an étale morphism is open. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

/-- Each field-valued point landing in `S` has a unique lift over its
own field. We use this also on non-closed subsets of a scheme. -/
def UniqueFieldLifts {A B : Scheme.{u}} (f : A ⟶ B) (S : Set B) : Prop :=
  ∀ ⦃K : Type u⦄ [Field K] (x : Spec (.of K) ⟶ B), Set.range x ⊆ S →
    ∃! y : Spec (.of K) ⟶ A, y ≫ f = x

theorem UniqueFieldLifts.mono {A B : Scheme.{u}} {f : A ⟶ B} {S T : Set B}
    (h : UniqueFieldLifts f S) (ht : T ⊆ S) : UniqueFieldLifts f T :=
  fun _ _ x hx => h x (hx.trans ht)

theorem uniqueFieldLifts_of_open {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f]
    {S : Set B} (hS : S ⊆ Set.range f) : UniqueFieldLifts f S := by
  intro K _ x hx
  refine ⟨IsOpenImmersion.lift f x (hx.trans hS), IsOpenImmersion.lift_fac _ _ _,
    fun y hy => ?_⟩
  rw [← cancel_mono f, hy, IsOpenImmersion.lift_fac]

variable {X : Scheme.{u}} {U V W : X.Etale}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {T : X.Etale}

/-- Two lifts to an étale object which agree on a field point agree in
a neighbourhood, hence yield equal germs of every section. -/
theorem agreeAt_of_lifts {K : Type u} [Field K]
    (j : T ⟶ U) (i k : W ⟶ T) (e : i ≫ j = k ≫ j)
    (x : Spec (.of K) ⟶ W.left) (he : x ≫ i.left = x ≫ k.left) (b : F.obj.obj (op T)) :
    AgreeAt F x (F.obj.map i.op b) (F.obj.map k.op b) := by
  have : Etale j.left := by
    have : Etale (j.left ≫ U.hom) := by
      rw [show j.left ≫ U.hom = T.hom from MorphismProperty.Over.w j]
      infer_instance
    exact Etale.of_comp _ U.hom
  let l := pullback.lift i.left k.left (show i.left ≫ j.left = k.left ≫ j.left from
    congrArg (fun a : W ⟶ U => a.left) e)
  let d := pullback.diagonal j.left
  let p := pullback.fst l d
  let Z := Scheme.Etale.mk (p ≫ W.hom)
  let g : Z ⟶ W := MorphismProperty.Over.homMk p rfl
  have hx : x ≫ l = (x ≫ i.left) ≫ d := by
    apply pullback.hom_ext
    · simp only [d, l, Category.assoc, pullback.lift_fst, pullback.diagonal_fst,
        Category.comp_id]
    · simp only [d, l, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
        Category.comp_id, he]
  have hg : g ≫ i = g ≫ k := by
    apply MorphismProperty.Over.Hom.ext
    change p ≫ i.left = p ≫ k.left
    have hp : p ≫ l = pullback.snd l d ≫ d := pullback.condition
    have h₁ := hp =≫ pullback.fst j.left j.left
    have h₂ := hp =≫ pullback.snd j.left j.left
    simp only [d, l, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullback.diagonal_fst, pullback.diagonal_snd] at h₁ h₂
    exact h₁.trans h₂.symm
  refine ⟨Z, g, pullback.lift _ _ hx, pullback.lift_fst _ _ _, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
    ← F.obj.map_comp, ← op_comp, ← op_comp, hg]

theorem overlap_of_uniqueFieldLifts (f : V ⟶ U) (j : T ⟶ U)
    (hj : UniqueFieldLifts j.left (Set.range f.left)ᶜ) (b : F.obj.obj (op T))
    (hb : ∀ t : T.left, j.left t ∈ Set.range f.left → AgreeAtPoint F t b 0)
    (i k : W ⟶ T) (e : i ≫ j = k ≫ j) :
    F.obj.map i.op b = F.obj.map k.op b := by
  apply sections_ext_at_residueFields
  intro w
  have he : i.left ≫ j.left = k.left ≫ j.left :=
    congrArg (fun a : W ⟶ U => a.left) e
  by_cases hw : (i.left ≫ j.left) w ∈ Set.range f.left
  · have hi := agreeAtPoint_pullback i w (hb _ hw)
    rw [he] at hw
    have hk := agreeAtPoint_pullback k w (hb _ hw)
    rw [map_zero] at hi hk
    exact hi.trans hk.symm
  · apply agreeAt_of_lifts j i k e
    have hu := hj (W.left.fromSpecResidueField w ≫ i.left ≫ j.left) (by
      rintro _ ⟨t, rfl⟩
      exact (congrArg (fun q => (i.left ≫ j.left) q ∈ (Set.range f.left)ᶜ)
        (fromSpecResidueField_apply w t)).mpr hw)
    exact hu.unique (Category.assoc _ _ _) ((Category.assoc _ _ _).trans
      (congrArg (fun a => W.left.fromSpecResidueField w ≫ a) he.symm))

end AlgebraicGeometry.Scheme.Nisnevich
