/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SupportSequence
public import Nyll.SchemeTheory.Nisnevich.SectionBoundary

/-! # Terminal evaluation and the two corepresentatives for sections

The free abelian sheaf of a terminal test object and the constant
integer sheaf yield the same sections, also under a change of terminal
test object. This fixes the normalization of the connecting maps.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace CategoryTheory.Sheaf.Support

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u + 1}]

variable {T U : C} (hT : IsTerminal T) (F : Sheaf J AddCommGrpCat.{u + 1})

theorem sections_terminalIso
    (g : (constantSheaf J AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ F) :
    sections T F ((terminalIso J hT).hom ≫ g) =
      AddCommGrpCat.uliftZMultiplesAddEquiv _
        ((constantSheafAdj J AddCommGrpCat.{u + 1} hT).homEquiv _ F g) := by
  let Z := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  let L := (constantSheaf J AddCommGrpCat.{u + 1}).obj Z
  let p := (constantSheafAdj J AddCommGrpCat.{u + 1} hT).homEquiv Z L (𝟙 L)
  have h : sections T L (terminalIso J hT).hom =
      AddCommGrpCat.uliftZMultiplesAddEquiv _ p :=
    (sections T L).apply_symm_apply _
  rw [sections_comp, h]
  conv_rhs => rw [← Category.id_comp g, Adjunction.homEquiv_naturality_right]
  rfl

variable [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]

theorem sections_globalEquiv (a : Sheaf.H.{u + 1} F 0) :
    sections T F (Ext.addEquiv₀ (globalEquiv hT F 0 a)) = Sheaf.H.equiv₀ F hT a := by
  have h : Ext.addEquiv₀ (globalEquiv hT F 0 a) =
      (terminalIso J hT).hom ≫ Ext.addEquiv₀ a := by
    apply (Ext.mk₀_bijective _ _).injective
    rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]
    rfl
  rw [h, sections_terminalIso]
  rfl

theorem equiv₀_terminal_map (hU : IsTerminal U) (i : U ⟶ T) (a : Sheaf.H.{u + 1} F 0) :
    F.obj.map i.op (Sheaf.H.equiv₀ F hT a) = Sheaf.H.equiv₀ F hU a := by
  let g := (sheafificationAdjunction J AddCommGrpCat.{u + 1}).homEquiv _ F (Ext.addEquiv₀ a)
  have h := g.naturality i.op
  exact (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h) (ULift.up 1)).symm

end CategoryTheory.Sheaf.Support
