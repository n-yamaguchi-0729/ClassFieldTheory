/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.TerminalSections

/-! # The boundary of a section with prescribed support

Pulling back the extension class gives a lift of the global connecting
map to cohomology with supports. A local lift to the middle sheaf computes
this class via the connecting map of the pair of test objects.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace CategoryTheory.Sheaf.Support

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u + 1}]
    [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]

variable {U V U' V' T : C} {S : ShortComplex (Sheaf J AddCommGrpCat.{u + 1})}
    (hS : S.ShortExact)

theorem globalEquiv_sectionBoundary (hT : IsTerminal T) (hU : IsTerminal U) (i : U ⟶ T)
    (s : S.X₃.obj.obj (op T)) :
    globalEquiv hU S.X₁ 1 (Sheaf.H.sectionBoundary hT hS s) =
      pull ((sections U S.X₃).symm (S.X₃.obj.map i.op s)) S.X₁ 1 hS.extClass := by
  let b := (Sheaf.H.equiv₀ S.X₃ hT).symm s
  have he : (terminalIso J hU).hom ≫ Ext.addEquiv₀ b =
      (sections U S.X₃).symm (S.X₃.obj.map i.op s) := by
    apply (sections U S.X₃).injective
    rw [sections_terminalIso, AddEquiv.apply_symm_apply]
    change Sheaf.H.equiv₀ S.X₃ hU b = _
    rw [← equiv₀_terminal_map hT S.X₃ hU i]
    exact congrArg (S.X₃.obj.map i.op) (AddEquiv.apply_symm_apply _ s)
  have hb : Sheaf.H.sectionBoundary hT hS s =
      pull (Ext.addEquiv₀ b) S.X₁ 1 hS.extClass := by
    change b.comp hS.extClass rfl = (Ext.mk₀ (Ext.addEquiv₀ b)).comp hS.extClass rfl
    rw [Ext.mk₀_addEquiv₀_apply]
  rw [hb]
  change pull (terminalIso J hU).hom S.X₁ 1 _ = _
  rw [pull_comp, he]

/-- The class associated to a supported section of the quotient sheaf. -/
def supportedBoundary (f : V ⟶ U) (a : pair J f ⟶ S.X₃) : supported f S.X₁ 1 :=
  pull a S.X₁ 1 hS.extClass

theorem supportedBoundary_forget (hT : IsTerminal T) (hU : IsTerminal U) (i : U ⟶ T)
    (f : V ⟶ U) (a : pair J f ⟶ S.X₃) (s : S.X₃.obj.obj (op T))
    (ha : supportedSection f a = S.X₃.obj.map i.op s) :
    (globalEquiv hU S.X₁ 1).symm (forgetSupport S.X₁ f 1 (supportedBoundary hS f a)) =
      Sheaf.H.sectionBoundary hT hS s := by
  apply (globalEquiv hU S.X₁ 1).symm_apply_eq.mpr
  rw [globalEquiv_sectionBoundary hS hT hU i, ← ha, supportedSection,
    AddEquiv.symm_apply_apply, forgetSupport, supportedBoundary, pull_comp]

theorem supportedBoundary_res (f : V ⟶ U) (g : V' ⟶ U') (i : V ⟶ V') (j : U ⟶ U')
    (e : i ≫ g = f ≫ j) (a : pair J g ⟶ S.X₃) :
    supportMap S.X₁ f g i j e 1 (supportedBoundary hS g a) =
      supportedBoundary hS f (pairMap J f g i j e ≫ a) :=
  pull_comp _ _ _

theorem supportedBoundary_lift (f : V ⟶ U) [Mono f] (a : pair J f ⟶ S.X₃)
    (b : S.X₂.obj.obj (op U)) (c : S.X₁.obj.obj (op V))
    (hb : S.g.hom.app (op U) b = supportedSection f a)
    (hc : S.f.hom.app (op V) c = S.X₂.obj.map f.op b) :
    supportedBoundary hS f a =
      connecting S.X₁ f 0 (Ext.mk₀ ((sections V S.X₁).symm c)) := by
  let t : pairComplex J f ⟶ S := ShortComplex.homMk
    ((sections V S.X₁).symm c) ((sections U S.X₂).symm b) a
    (by
      apply (sections V S.X₂).injective
      change sections V S.X₂ (_ ≫ S.f) = sections V S.X₂ ((free J).map f ≫ _)
      rw [sections_comp, sections_map, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply, hc])
    (by
      apply (sections U S.X₃).injective
      change sections U S.X₃ (_ ≫ S.g) = supportedSection f a
      rw [sections_comp, AddEquiv.apply_symm_apply, hb])
  exact ((pair_shortExact J f).extClass_naturality hS t).symm

end CategoryTheory.Sheaf.Support
