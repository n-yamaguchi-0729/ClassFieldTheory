/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SplitEvaluation
public import Nyll.SchemeTheory.Nisnevich.OpenCohomology

/-! # The support boundary in degree zero on actual sections -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V U' V' : X.Etale}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

theorem cohomologyZeroEquiv_symm_res (g : V ⟶ U) (a : F.obj.obj (op U)) :
    (cohomologyZeroEquiv V F).symm (F.obj.map g.op a) =
      res F g 0 ((cohomologyZeroEquiv U F).symm a) := by
  apply (cohomologyZeroEquiv V F).symm_apply_eq.mpr
  rw [cohomologyZeroEquiv_res, AddEquiv.apply_symm_apply]

/-- Connect a section over a subobject to relative cohomology in degree one. -/
def supportSectionBoundary (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (f : V ⟶ U) [Mono f] : F.obj.obj (op V) →+ supported f F 1 :=
  (connecting F f 0).comp (cohomologyZeroEquiv V F).symm.toAddMonoidHom

theorem supportSectionBoundary_eq_zero_iff (f : V ⟶ U) [Mono f] (a : F.obj.obj (op V)) :
    supportSectionBoundary F f a = 0 ↔ ∃ b, F.obj.map f.op b = a := by
  change connecting F f 0 ((cohomologyZeroEquiv V F).symm a) = 0 ↔ _
  rw [connecting_eq_zero_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨cohomologyZeroEquiv U F b, ?_⟩
    rw [← cohomologyZeroEquiv_res, hb, AddEquiv.apply_symm_apply]
  · rintro ⟨b, rfl⟩
    exact ⟨(cohomologyZeroEquiv U F).symm b, (cohomologyZeroEquiv_symm_res f b).symm⟩

theorem supportSectionBoundary_natural (f : V ⟶ U) (g : V' ⟶ U') [Mono f] [Mono g]
    (i : V ⟶ V') (j : U ⟶ U') (e : i ≫ g = f ≫ j) (a : F.obj.obj (op V')) :
    supportSectionBoundary F f (F.obj.map i.op a) =
      supportMap F f g i j e 1 (supportSectionBoundary F g a) :=
  (congrArg (connecting F f 0) (cohomologyZeroEquiv_symm_res i a)).trans
    (connecting_map f g i j e _)

variable {A B : X.Opens}

/-- The boundary of a section over an open, supported on its complement. -/
def relSectionBoundary (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (h : A ≤ B) : F.obj.obj (op (testObj A)) →+ RelH F h 1 :=
  supportSectionBoundary F (testMap h)

theorem relSectionBoundary_eq_zero_iff (h : A ≤ B) (a : F.obj.obj (op (testObj A))) :
    relSectionBoundary F h a = 0 ↔ ∃ b, F.obj.map (testMap h).op b = a :=
  supportSectionBoundary_eq_zero_iff (testMap h) a

end AlgebraicGeometry.Scheme.Nisnevich
