/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SupportedBoundary
public import Nyll.SchemeTheory.Nisnevich.ClosedSum
public import Nyll.SchemeTheory.Nisnevich.OpenSectionBoundary

/-! # Connecting a quotient section supported on finitely many closed points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}}

variable {S : ShortComplex (Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})}
    (hS : S.ShortExact) {R T : Finset (closedPoints X)}

local notation "j" R:max => testMap (le_top : punctured R ≤ ⊤)
local notation "E" => testObj (⊤ : X.Opens)

/-- The extension class with the finite support of a quotient section. -/
def finiteSectionBoundary (R : Finset (closedPoints X)) (s : S.X₃.obj.obj (op E))
    (hs : S.X₃.obj.map (j R).op s = 0) : FiniteSupportH S.X₁ R 1 :=
  supportedBoundary hS (j R) (exists_supportedSection (j R) s hs).choose

theorem finiteSectionBoundary_forget {V : X.Etale} (hV : IsTerminal V) (i : E ⟶ V)
    (s : S.X₃.obj.obj (op V)) (h : S.X₃.obj.map (j R).op (S.X₃.obj.map i.op s) = 0) :
    openTopEquiv S.X₁ 1 (forgetFinite S.X₁ R 1
      (finiteSectionBoundary hS R (S.X₃.obj.map i.op s) h)) =
      Sheaf.H.sectionBoundary hV hS s :=
  supportedBoundary_forget hS hV (terminal_open X) i (j R) _ s
    (exists_supportedSection (j R) _ h).choose_spec

theorem finiteSectionBoundary_lift (b : S.X₂.obj.obj (op E))
    (c : S.X₁.obj.obj (op (testObj (punctured R))))
    (hc : S.f.hom.app _ c = S.X₂.obj.map (j R).op b)
    (s : S.X₃.obj.obj (op E)) (hs : S.X₃.obj.map (j R).op s = 0)
    (hb : S.g.hom.app _ b = s) :
    finiteSectionBoundary hS R s hs = relSectionBoundary S.X₁ le_top c := by
  have he : (cohomologyZeroEquiv _ S.X₁).symm c =
      Ext.mk₀ ((sections _ S.X₁).symm c) := by
    have h : Ext.addEquiv₀ ((cohomologyZeroEquiv _ S.X₁).symm c) =
        (sections _ S.X₁).symm c :=
      (sections _ S.X₁).eq_symm_apply.mpr ((cohomologyZeroEquiv _ S.X₁).apply_symm_apply c)
    rw [← h, Ext.mk₀_addEquiv₀_apply]
  change _ = connecting S.X₁ (j R) 0 ((cohomologyZeroEquiv _ S.X₁).symm c)
  rw [he]
  exact supportedBoundary_lift hS (j R) _ b c
    (hb.trans (exists_supportedSection (j R) s hs).choose_spec.symm) hc

theorem finiteSectionBoundary_enlarge (i : R ⊆ T) (s : S.X₃.obj.obj (op E))
    (hs : S.X₃.obj.map (j R).op s = 0) (ht : S.X₃.obj.map (j T).op s = 0) :
    enlargeSupport S.X₁ i 1 (finiteSectionBoundary hS R s hs) =
      finiteSectionBoundary hS T s ht := by
  change relRes S.X₁ le_top le_top (punctured_antitone i) le_rfl 1
    (supportedBoundary hS (j R) _) = supportedBoundary hS (j T) _
  rw [relRes, supportedBoundary_res]
  apply congrArg (supportedBoundary hS (j T))
  apply (supportedSection_injective (j T))
  rw [supportedSection_map, (exists_supportedSection (j R) s hs).choose_spec,
    (exists_supportedSection (j T) s ht).choose_spec, testMap_id, op_id,
    CategoryTheory.Functor.map_id]
  rfl

theorem finiteSectionBoundary_add (s t : S.X₃.obj.obj (op E))
    (hs : S.X₃.obj.map (j R).op s = 0) (ht : S.X₃.obj.map (j R).op t = 0)
    (h : S.X₃.obj.map (j R).op (s + t) = 0) :
    finiteSectionBoundary hS R (s + t) h =
      finiteSectionBoundary hS R s hs + finiteSectionBoundary hS R t ht := by
  let a := exists_supportedSection (j R) s hs
  let b := exists_supportedSection (j R) t ht
  have e : (exists_supportedSection (j R) (s + t) h).choose = a.choose + b.choose := by
    apply supportedSection_injective (j R)
    rw [(exists_supportedSection (j R) (s + t) h).choose_spec, supportedSection,
      Preadditive.comp_add, map_add]
    exact congrArg₂ (· + ·) a.choose_spec.symm b.choose_spec.symm
  unfold finiteSectionBoundary supportedBoundary
  rw [e]
  exact pull_add _ _ _

end AlgebraicGeometry.Scheme.Nisnevich
