/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportGeometry
public import Nyll.SchemeTheory.Nisnevich.OpenSectionBoundary
public import Nyll.SchemeTheory.Nisnevich.OpenTest
public import Nyll.SchemeTheory.Nisnevich.Excision
public import Nyll.SchemeTheory.Nisnevich.Slice

/-! # Open subobjects of a test object near a closed point -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V : X.Etale}
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

/-- Restrict inside the given test object along an inclusion of opens. -/
def inside {A B : U.left.Opens} (i : A ≤ B) : openTest U A ⟶ openTest U B :=
  MorphismProperty.Over.homMk (U.left.homOfLE i) (by
    change U.left.homOfLE i ≫ B.ι ≫ U.hom = A.ι ≫ U.hom
    rw [← Category.assoc, U.left.homOfLE_ι])

instance inside_open {A B : U.left.Opens} (i : A ≤ B) :
    IsOpenImmersion (inside (U := U) i).left :=
  inferInstanceAs (IsOpenImmersion (U.left.homOfLE i))

instance inside_mono {A B : U.left.Opens} (i : A ≤ B) : Mono (inside (U := U) i) :=
  mono_of_open _

theorem inside_comp {A B C : U.left.Opens} (i : A ≤ B) (j : B ≤ C) :
    inside (U := U) i ≫ inside j = inside (i.trans j) :=
  MorphismProperty.Over.Hom.ext (U.left.homOfLE_homOfLE i j)

theorem inside_inclusion {A B : U.left.Opens} (i : A ≤ B) :
    inside i ≫ openInclusion U B = openInclusion U A :=
  MorphismProperty.Over.Hom.ext (U.left.homOfLE_ι i)

theorem restrict_inside {A B : U.left.Opens} (i : A ≤ B)
    (s : G.obj.obj (op (openTest U B))) :
    ((restrictSheaf U).obj G).obj.map (testMap i).op s = G.obj.map (inside i).op s := rfl

/-- Restrict an arrow of test objects to specified opens. -/
def onOpens (f : V ⟶ U) {A : V.left.Opens} {B : U.left.Opens}
    (i : A ≤ f.left ⁻¹ᵁ B) : openTest V A ⟶ openTest U B :=
  MorphismProperty.Over.homMk (f.left.resLE B A i) (by
    change f.left.resLE B A i ≫ B.ι ≫ U.hom = A.ι ≫ V.hom
    rw [← Category.assoc, Hom.resLE_comp_ι, Category.assoc, MorphismProperty.Over.w f])

theorem onOpens_inclusion (f : V ⟶ U) {A : V.left.Opens} {B : U.left.Opens}
    (i : A ≤ f.left ⁻¹ᵁ B) :
    onOpens f i ≫ openInclusion U B = openInclusion V A ≫ f :=
  MorphismProperty.Over.Hom.ext (Hom.resLE_comp_ι _ i)

/-- Restrict the structural arrow of a test object to an ambient open. -/
def toOpen (U : X.Etale) {A : U.left.Opens} {B : X.Opens}
    (i : A ≤ U.hom ⁻¹ᵁ B) : openTest U A ⟶ testObj B :=
  MorphismProperty.Over.homMk (U.hom.resLE B A i) (Hom.resLE_comp_ι _ i)

/-- The unique arrow from a test object to the top open. -/
def toTop (U : X.Etale) : U ⟶ testObj (⊤ : X.Opens) :=
  (terminal_open X).from U

theorem toOpen_top (U : X.Etale) {A : U.left.Opens} {B : X.Opens} (i : A ≤ U.hom ⁻¹ᵁ B) :
    toOpen U i ≫ testMap le_top = openInclusion U A ≫ toTop U :=
  (terminal_open X).hom_ext _ _

/-- A section whose restriction near the omitted point extends across
that point has zero boundary, by excision. -/
theorem boundary_eq_zero_of_nearby {A D : U.left.Opens}
    (hD : (A : Set U.left)ᶜ ⊆ D)
    (s : G.obj.obj (op (openTest U A))) (t : G.obj.obj (op (openTest U D)))
    (h : G.obj.map (inside (U := U) (inf_le_right : D ⊓ A ≤ A)).op s =
      G.obj.map (inside (U := U) (inf_le_left : D ⊓ A ≤ D)).op t) :
    supportSectionBoundary G (openInclusion U A) s = 0 := by
  let f := openInclusion U A
  let g := inside (U := U) (inf_le_left : D ⊓ A ≤ D)
  let i := inside (U := U) (inf_le_right : D ⊓ A ≤ A)
  let j := openInclusion U D
  have e : i ≫ f = g ≫ j :=
    (inside_inclusion _).trans (inside_inclusion _).symm
  have hp : ∀ z : (openTest U D).left, j.left z ∈ Set.range f.left → z ∈ Set.range g.left := by
    intro z hz
    rw [show Set.range f.left = _ from range_openInclusion U A] at hz
    exact (mem_range_testMap (inf_le_left : D ⊓ A ≤ D) _).mpr ⟨z.property, hz⟩
  have hj : UniqueFieldLifts j.left (Set.range f.left)ᶜ := by
    apply uniqueFieldLifts_of_open
    rw [show Set.range f.left = _ from range_openInclusion U A,
      show Set.range j.left = _ from range_openInclusion U D]
    exact hD
  apply (supportMap_bijective_of_excision f g i j e hp hj G 1).injective
  rw [map_zero]
  exact (supportSectionBoundary_natural g f i j e s).symm.trans
    ((supportSectionBoundary_eq_zero_iff g _).mpr ⟨t, h.symm⟩)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
