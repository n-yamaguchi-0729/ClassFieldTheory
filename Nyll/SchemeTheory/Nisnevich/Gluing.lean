/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalSections
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-! # Gluing sections from compatible local representatives

The representatives may be global sections which only give the desired
answer on an open neighbourhood of the corresponding point. Equality on
intersections is checked on Nisnevich neighbourhoods. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}} {K L : Type u} [Field K] [Field L] {U V : X.Etale}
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

/-- A compatible family on a cover by open immersions glues. -/
theorem glue_on_open_cover {ι : Type u} (V : ι → X.Etale) (f : ∀ i, V i ⟶ U)
    [∀ i, IsOpenImmersion (f i).left]
    (hc : ∀ x : U.left, ∃ i, x ∈ Set.range (f i).left)
    (a : ι → F.obj.obj (op U))
    (ha : ∀ i j (x : U.left), x ∈ Set.range (f i).left → x ∈ Set.range (f j).left →
      AgreeAtPoint F x (a i) (a j)) :
    ∃ b : F.obj.obj (op U), ∀ i x, x ∈ Set.range (f i).left → AgreeAtPoint F x b (a i) := by
  have hcover : Sieve.ofArrows V f ∈ X.smallNisnevichTopology U := by
    apply mem_smallNisnevichTopology_iff.mpr
    intro x
    obtain ⟨i, hi⟩ := hc x
    exact ⟨_, _, Sieve.ofArrows_mk V f i, exists_open_lift_at_point (f i) x hi⟩
  let P : X.Etaleᵒᵖ ⥤ Type (u + 1) := F.obj ⋙ CategoryTheory.forget AddCommGrpCat.{u + 1}
  let c (i : ι) := F.obj.map (f i).op (a i)
  have hcomp : Presieve.Arrows.Compatible P f c := by
    intro i j W g k he
    change F.obj.map g.op (F.obj.map (f i).op (a i)) =
      F.obj.map k.op (F.obj.map (f j).op (a j))
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp, he]
    apply map_eq_of_agreeAtPoint
    intro w
    apply ha
    · rw [← he]
      exact ⟨g.left w, rfl⟩
    · exact ⟨k.left w, rfl⟩
  have hs : Presieve.IsSheafFor P (Presieve.ofArrows V f) := by
    apply (Presieve.isSheafFor_iff_generate _).mpr
    exact (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose _ (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj F).property _ hcover
  obtain ⟨b, hb, _⟩ := (Presieve.isSheafFor_arrows_iff P f).mp hs c hcomp
  exact ⟨b, fun i _ hx => agreeAtPoint_of_map_eq (f i) hx (hb i)⟩

/-- A pointwise assignment of sections is induced on germs by a unique
section if every representative works throughout a neighbourhood. -/
theorem existsUnique_of_local_representatives (a : U.left → F.obj.obj (op U))
    (ha : ∀ x : U.left, ∃ W : U.left.Opens, x ∈ W ∧ ∀ y ∈ W, AgreeAtPoint F y (a x) (a y)) :
    ∃! b : F.obj.obj (op U), ∀ x, AgreeAtPoint F x b (a x) := by
  choose W hW h using ha
  let Y (x : U.left) := Scheme.Etale.mk ((W x).ι ≫ U.hom)
  let f (x : U.left) : Y x ⟶ U := MorphismProperty.Over.homMk (W x).ι rfl
  have : ∀ x, IsOpenImmersion (f x).left :=
    fun x => inferInstanceAs (IsOpenImmersion (W x).ι)
  have hf (x : U.left) : Set.range (f x).left = (W x : Set U.left) :=
    Scheme.Opens.range_ι (W x)
  have hr (x : U.left) : x ∈ Set.range (f x).left := (hf x).symm ▸ hW x
  obtain ⟨b, hb⟩ := glue_on_open_cover Y f (fun x => ⟨x, hr x⟩) a (F := F) (by
    intro x z y hxy hzy
    rw [hf] at hxy hzy
    exact (h x y hxy).trans (h z y hzy).symm)
  refine ⟨b, fun x => hb x x (hr x), ?_⟩
  intro b' hb'
  exact sections_ext_at_residueFields fun x => (hb' x).trans (hb x x (hr x)).symm

end AlgebraicGeometry.Scheme.Nisnevich
