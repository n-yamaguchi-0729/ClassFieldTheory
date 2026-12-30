/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.FiniteSectionBoundary
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportGeneric
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportSingularProjection

/-! # Reading a local term of a principal section on a curve

If a quotient section is supported at one closed point and differs from
a principal section away from that point, its boundary is the corresponding
component of the coniveau differential. The computation uses the finite
support of the difference, so no choice of local parameter enters it.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}}

open MilnorSupport

variable {S : ShortComplex (Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})}
    (hS : S.ShortExact) {R T : Finset (closedPoints X)}

local notation "j" R:max => testMap (le_top : punctured R ≤ ⊤)
local notation "E" => testObj (⊤ : X.Opens)

theorem section_zero_of_support_subset
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (i : R ⊆ T) {s : F.obj.obj (op E)} (h : F.obj.map (j R).op s = 0) :
    F.obj.map (j T).op s = 0 := by
  have he : testMap (punctured_antitone i) ≫ j R = j T := testMap_comp _ _
  rw [← he, op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, h, map_zero]

theorem finiteSectionBoundary_projection (x : closedPoints X) (hx : x ∈ R)
    (i : T ⊆ R) (htx : x ∉ T)
    (s t : S.X₃.obj.obj (op E))
    (hs : S.X₃.obj.map (testMap (le_top : punctured {x} ≤ ⊤)).op s = 0)
    (ht : S.X₃.obj.map (j T).op t = 0)
    (b : S.X₂.obj.obj (op E)) (hb : S.g.hom.app _ b = s + t)
    (c : S.X₁.obj.obj (op (testObj (punctured R))))
    (hc : S.f.hom.app _ c = S.X₂.obj.map (j R).op b) :
    projection S.X₁ x 1 (fromFinite S.X₁ R 1 (relSectionBoundary S.X₁ le_top c)) =
      finiteSectionBoundary hS {x} s hs := by
  have hr := Finset.singleton_subset_iff.mpr hx
  have hsr := section_zero_of_support_subset hr hs
  have htr := section_zero_of_support_subset i ht
  have h : S.X₃.obj.map (j R).op (s + t) = 0 := by rw [map_add, hsr, htr, add_zero]
  have he : finiteSectionBoundary hS R (s + t) h = relSectionBoundary S.X₁ le_top c :=
    finiteSectionBoundary_lift hS b c hc _ h hb
  rw [← he]
  rw [finiteSectionBoundary_add hS s t hsr htr h, map_add,
    ← finiteSectionBoundary_enlarge hS hr s hs hsr,
    ← finiteSectionBoundary_enlarge hS i t ht htr, fromFinite_enlarge,
    fromFinite_enlarge, fromFinite_singleton, map_add, projection_pointIn,
    projection_fromFinite_zero x htx, add_zero]

variable [IsIntegral X] [NoetherianSpace X] (hd : height (genericPoint X) = 1)

theorem finiteSectionBoundary_pointBoundary (x : closedPoints X) (hx : x ∈ R)
    (i : T ⊆ R) (htx : x ∉ T)
    (s t : S.X₃.obj.obj (op E))
    (hs : S.X₃.obj.map (testMap (le_top : punctured {x} ≤ ⊤)).op s = 0)
    (ht : S.X₃.obj.map (j T).op t = 0)
    (b : S.X₂.obj.obj (op E)) (hb : S.g.hom.app _ b = s + t)
    (c : S.X₁.obj.obj (op (testObj (punctured R))))
    (hc : S.f.hom.app _ c = S.X₂.obj.map (j R).op b) :
    projection S.X₁ x 1 (pointBoundary S.X₁ (genericOne hd) 0
      (genericSection S.X₁ (punctured R) ((genericOne hd).mem_punctured R) c)) =
      finiteSectionBoundary hS {x} s hs := by
  have h : genericPoint X ∈ punctured R := (genericOne hd).mem_punctured R
  exact (congrArg (projection S.X₁ x 1) (pointBoundary_genericSection (G := S.X₁) hd h c)).trans
    (finiteSectionBoundary_projection hS x hx i htx s t hs ht b hb c hc)

end AlgebraicGeometry.Scheme.Nisnevich
