/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportGeneric
public import Nyll.SchemeTheory.Nisnevich.PointCoefficients

/-! # Degree-zero local cohomology at the generic point

The stage supported on the closure of a dense point is just the group
of sections. Thus local cohomology in degree zero is computed by
ordinary germs on Zariski open neighbourhoods. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V : X.Opens}
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

theorem cohomologyZeroEquiv_natural (t : F ⟶ G) (W : X.Etale) (a : cohomology W F 0) :
    cohomologyZeroEquiv W G (coeff _ t 0 a) =
      t.hom.app (op W) (cohomologyZeroEquiv W F a) := by
  have e : Ext.addEquiv₀ (coeff _ t 0 a) = Ext.addEquiv₀ a ≫ t := by
    apply (Ext.mk₀_bijective _ _).injective
    rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]
    rfl
  exact (congrArg (sections W G) e).trans (sections_comp _ t)

variable [IrreducibleSpace X]

/-- At the generic point there is no support constraint on sections. -/
def genericSectionEquiv (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (U : X.Opens) : ClosureH F (genericPoint X) U 0 ≃+ F.obj.obj (op (testObj U)) :=
  (AddEquiv.ofBijective _ (MilnorSupport.closureForget_bijective_of_generic
    genericPoint_specializes U F)).trans (cohomologyZeroEquiv (testObj U) F)

theorem genericSectionEquiv_apply (a : ClosureH F (genericPoint X) U 0) :
    genericSectionEquiv F U a =
      cohomologyZeroEquiv (testObj U) F (closureForget F (genericPoint X) U 0 a) := rfl

theorem genericSectionEquiv_res (h : U ≤ V) (a : ClosureH F (genericPoint X) V 0) :
    genericSectionEquiv F U (closureRes F (genericPoint X) h 0 a) =
      F.obj.map (testMap h).op (genericSectionEquiv F V a) := by
  rw [genericSectionEquiv_apply, closureForget_res]
  exact cohomologyZeroEquiv_res (testMap h) _

theorem genericSectionEquiv_natural (t : F ⟶ G) (a : ClosureH F (genericPoint X) U 0) :
    genericSectionEquiv G U (closureMap t (genericPoint X) U 0 a) =
      t.hom.app (op (testObj U)) (genericSectionEquiv F U a) := by
  rw [genericSectionEquiv_apply, ← closureMap_forget]
  exact cohomologyZeroEquiv_natural t (testObj U) _

/-- The class of a section in degree-zero local cohomology at the generic point. -/
def genericSection (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (U : X.Opens) (h : genericPoint X ∈ U) :
    F.obj.obj (op (testObj U)) →+ PointH F (genericPoint X) 0 :=
  (pointClass F (genericPoint X) h 0).comp (genericSectionEquiv F U).symm.toAddMonoidHom

theorem genericSection_equiv (h : genericPoint X ∈ U) (a : ClosureH F (genericPoint X) U 0) :
    genericSection F U h (genericSectionEquiv F U a) = pointClass F (genericPoint X) h 0 a := by
  rw [genericSection, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]

theorem exists_genericSection (a : PointH F (genericPoint X) 0) :
    ∃ (U : X.Opens) (h : genericPoint X ∈ U) (s : F.obj.obj (op (testObj U))),
      genericSection F U h s = a := by
  obtain ⟨U, h, b, rfl⟩ := exists_pointClass a
  exact ⟨U, h, _, genericSection_equiv h b⟩

theorem genericSection_res (h : genericPoint X ∈ U) (i : U ≤ V)
    (s : F.obj.obj (op (testObj V))) :
    genericSection F U h (F.obj.map (testMap i).op s) = genericSection F V (i h) s := by
  obtain ⟨a, rfl⟩ := (genericSectionEquiv F V).surjective s
  rw [← genericSectionEquiv_res, genericSection_equiv, genericSection_equiv, pointClass_res]

theorem genericSection_natural (t : F ⟶ G) (h : genericPoint X ∈ U)
    (s : F.obj.obj (op (testObj U))) :
    pointMap t (genericPoint X) 0 (genericSection F U h s) =
      genericSection G U h (t.hom.app (op (testObj U)) s) := by
  obtain ⟨a, rfl⟩ := (genericSectionEquiv F U).surjective s
  rw [← genericSectionEquiv_natural, genericSection_equiv, genericSection_equiv, pointMap_class]

theorem genericSection_eq_zero_iff (h : genericPoint X ∈ U) (s : F.obj.obj (op (testObj U))) :
    genericSection F U h s = 0 ↔
      ∃ (V : X.Opens) (_ : genericPoint X ∈ V) (i : V ≤ U), F.obj.map (testMap i).op s = 0 := by
  obtain ⟨a, rfl⟩ := (genericSectionEquiv F U).surjective s
  rw [genericSection_equiv, pointClass_eq_zero_iff]
  simp only [← genericSectionEquiv_res, AddEquiv.map_eq_zero_iff]

end AlgebraicGeometry.Scheme.Nisnevich
