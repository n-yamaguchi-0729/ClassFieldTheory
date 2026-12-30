/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.GenericSections
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportGeometry
public import Nyll.SchemeTheory.Nisnevich.OpenSectionBoundary

/-! # Boundaries of sections at the generic point of a divisor

For a point with a discrete valuation ring as stalk, every generic
section is represented on some neighbourhood minus the point closure.
This cofinality also identifies sections with equal generic germ after
a further shrinking. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open MilnorSupport

variable {X : Scheme.{u}} {U V : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {x : X}

local notation "η" => genericPoint X

/-- The boundary of a section off a point closure, before passage to the colimit. -/
def closureSectionBoundary (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (x : X) (U : X.Opens) :
    F.obj.obj (op (testObj (U ⊓ awayPoint x))) →+ ClosureH F x U 1 :=
  relSectionBoundary F (inf_le_left : U ⊓ awayPoint x ≤ U)

theorem closureSectionBoundary_eq_zero_iff (s : F.obj.obj (op (testObj (U ⊓ awayPoint x)))) :
    closureSectionBoundary F x U s = 0 ↔
      ∃ b, F.obj.map (testMap (inf_le_left : U ⊓ awayPoint x ≤ U)).op b = s :=
  relSectionBoundary_eq_zero_iff inf_le_left s

theorem closureSectionBoundary_res (h : V ≤ U)
    (s : F.obj.obj (op (testObj (U ⊓ awayPoint x)))) :
    closureRes F x h 1 (closureSectionBoundary F x U s) =
      closureSectionBoundary F x V
        (F.obj.map (testMap (inf_le_inf_right (awayPoint x) h)).op s) :=
  (supportSectionBoundary_natural (testMap (inf_le_left : V ⊓ awayPoint x ≤ V))
    (testMap inf_le_left) (testMap (inf_le_inf_right (awayPoint x) h)) (testMap h)
    (by rw [testMap_comp, testMap_comp]) s).symm

/-- A section on a punctured neighbourhood defines a local class at the point. -/
def codimOneSection (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (x : X) (h : x ∈ U) :
    F.obj.obj (op (testObj (U ⊓ awayPoint x))) →+ PointH F x 1 :=
  (pointClass F x h 1).comp (closureSectionBoundary F x U)

theorem codimOneSection_res (h : x ∈ V) (i : V ≤ U)
    (s : F.obj.obj (op (testObj (U ⊓ awayPoint x)))) :
    codimOneSection F x h (F.obj.map (testMap (inf_le_inf_right (awayPoint x) i)).op s) =
      codimOneSection F x (i h) s := by
  rw [codimOneSection, AddMonoidHom.comp_apply, ← closureSectionBoundary_res, pointClass_res]
  rfl

variable [IsIntegral X] [NoetherianSpace X] [IsDiscreteValuationRing (X.presheaf.stalk x)]

omit [NoetherianSpace X] in
theorem punctured_generic_mem (h : x ∈ U) : genericPoint X ∈ U ⊓ awayPoint x :=
  ⟨(genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr ⟨x, trivial, h⟩,
    generic_mem_awayPoint x⟩

theorem exists_puncturedSection (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]
    (a : PointH F (η) 0) :
    ∃ (V : X.Opens) (h : x ∈ V) (s : F.obj.obj (op (testObj (V ⊓ awayPoint x)))),
      genericSection F _ (punctured_generic_mem h) s = a := by
  obtain ⟨U, hu, s, rfl⟩ := exists_genericSection a
  obtain ⟨V, hv, i⟩ := exists_near_puncture x U hu
  exact ⟨V, hv, _, genericSection_res (punctured_generic_mem hv) i s⟩

theorem codimOneSection_eq_zero (h : x ∈ U)
    (s : F.obj.obj (op (testObj (U ⊓ awayPoint x))))
    (hs : genericSection F _ (punctured_generic_mem h) s = 0) :
    codimOneSection F x h s = 0 := by
  obtain ⟨D, hd, i, he⟩ := (genericSection_eq_zero_iff _ s).mp hs
  obtain ⟨V, hv, j⟩ := exists_near_puncture x D hd
  have hw : x ∈ V ⊓ U := ⟨hv, h⟩
  have k : (V ⊓ U) ⊓ awayPoint x ≤ D := (inf_le_inf_right _ inf_le_left).trans j
  have l : V ⊓ U ≤ U := inf_le_right
  rw [← codimOneSection_res hw l]
  have ht : F.obj.map (testMap (inf_le_inf_right (awayPoint x) l)).op s = 0 := by
    rw [← testMap_comp k i,
      op_comp, Functor.map_comp, ConcreteCategory.comp_apply, he, map_zero]
  rw [ht, map_zero]

theorem codimOneSection_eq (h : x ∈ U) (k : x ∈ V)
    (s : F.obj.obj (op (testObj (U ⊓ awayPoint x))))
    (t : F.obj.obj (op (testObj (V ⊓ awayPoint x))))
    (he : genericSection F _ (punctured_generic_mem h) s =
      genericSection F _ (punctured_generic_mem k) t) :
    codimOneSection F x h s = codimOneSection F x k t := by
  have hw : x ∈ U ⊓ V := ⟨h, k⟩
  rw [← codimOneSection_res hw (inf_le_left : U ⊓ V ≤ U),
    ← codimOneSection_res hw (inf_le_right : U ⊓ V ≤ V), ← sub_eq_zero, ← map_sub]
  apply codimOneSection_eq_zero
  rw [map_sub, genericSection_res, genericSection_res, he, sub_self]

end AlgebraicGeometry.Scheme.Nisnevich
