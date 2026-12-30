/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.MilnorDivisorSequence
public import Nyll.SchemeTheory.Nisnevich.FiniteSectionProjection
public import Nyll.SchemeTheory.Nisnevich.LocalSections

/-! # Changing finite support using the germs of a global divisor -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Order
open AlgebraicGeometry AlgebraicGeometry.Scheme.Nisnevich
open CategoryTheory.Sheaf.Support

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}}

local notation "j" R:max => testMap (le_top : punctured R ≤ ⊤)
local notation "E" => testObj (⊤ : X.Opens)

/-- The canonical map to the identity test scheme. -/
def testToBase (V : X.Opens) : testObj V ⟶ baseObject X :=
  MorphismProperty.Over.homMk V.ι (Category.comp_id _)

variable {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {s : F.obj.obj (op (baseObject X))}

theorem testToBase_res {V W : X.Opens} (h : V ≤ W) (s : F.obj.obj (op (baseObject X))) :
    F.obj.map (testMap h).op (F.obj.map (testToBase W).op s) =
      F.obj.map (testToBase V).op s := by
  have e : testMap h ≫ testToBase W = testToBase V := (baseObject_isTerminal X).hom_ext _ _
  rw [← e, op_comp, CategoryTheory.Functor.map_comp]
  rfl

theorem section_zero_on_punctured {R : Finset (closedPoints X)}
    (h : ∀ y ∈ punctured R, AgreeAtPoint F y s 0) :
    F.obj.map (j R).op (F.obj.map (testToBase ⊤).op s) = 0 := by
  rw [testToBase_res]
  exact map_eq_zero_of_agreeAtPoint _ fun y => h y.val y.property

theorem agree_zero_on_punctured {R : Finset (closedPoints X)}
    (h : F.obj.map (j R).op (F.obj.map (testToBase ⊤).op s) = 0) :
    ∀ y ∈ punctured R, AgreeAtPoint F y s 0 := by
  rw [testToBase_res] at h
  have : IsOpenImmersion (testToBase (punctured R)).left :=
    inferInstanceAs (IsOpenImmersion (punctured R).ι)
  intro y hy
  exact agreeAtPoint_of_map_eq (testToBase (punctured R)) ⟨⟨y, hy⟩, rfl⟩
    (h.trans (map_zero _).symm)

theorem section_supported_at (x : closedPoints X)
    (h : ∀ y : X, y ≠ x.val → AgreeAtPoint F y s 0) :
    F.obj.map (testMap (le_top : punctured {x} ≤ ⊤)).op (F.obj.map (testToBase ⊤).op s) =
      0 :=
  section_zero_on_punctured fun y hy =>
    h y (fun he => (mem_punctured _ _).mp hy x (Finset.mem_singleton_self _) he.symm)

open Classical in
theorem section_support_erase (x : closedPoints X) {R : Finset (closedPoints X)}
    (h : F.obj.map (j R).op (F.obj.map (testToBase ⊤).op s) = 0)
    (hx : AgreeAtPoint F x.val s 0) :
    F.obj.map (j (R.erase x)).op (F.obj.map (testToBase ⊤).op s) = 0 := by
  apply section_zero_on_punctured
  intro y hy
  by_cases e : y = x.val
  · exact e.symm ▸ hx
  refine agree_zero_on_punctured h y ((mem_punctured _ _).mpr fun z hz he => ?_)
  have hne : z ≠ x := fun hzx => e (he.symm.trans (congrArg Subtype.val hzx))
  exact (mem_punctured _ _).mp hy z (Finset.mem_erase.mpr ⟨hne, hz⟩) he

end HigherDimensionalClassFieldTheory.KatoSaito
