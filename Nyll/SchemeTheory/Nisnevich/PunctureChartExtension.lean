/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturePointDescent

/-! # Uniqueness of the extensions to pointed charts

Pulled-back functions together with branch relations exhaust the
functions on the chart. Consequently any chart extension used for
descent is unique and agrees with evaluation on the corresponding
point classes. -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open scoped DirectSum
open Stacks.Chow RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal

variable {P : X.Etale} {D : P.left.Opens} {y : P.left}
    [IsIntegral X] [IsIntegral P.left] (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

local notation "f" => schemeMap P
local notation "L" => I.comap (schemeMap P)
local notation "lh" => generic_not_mem_comap I hi P
local notation "N" => relative (symbolsFunctor 2) I
local notation "M" => relative (symbolsFunctor 2) (I.comap (schemeMap P))
local notation "t" => restrictRelativeIso P (symbolsFunctor 2) I

variable [IsNoetherian X] [IsNormal X] [IsNoetherian P.left] [IsNormal P.left]
    (c : PointExcision (schemeMap P) x y)
    (hd : coheight x = 2) (he : coheight y = 2)

local notation "J" => I.stalkIdeal x
local notation "B" => IdealSheafData.stalkIdeal (I.comap (schemeMap P)) y

variable {C : Type v} [AddCommGroup C]
    [IsRegularLocalRing (X.presheaf.stalk x)]

attribute [local instance] IsRegularLocalRing.uniqueFactorizationMonoid

include hi in
theorem exists_chartBranchPull_mod_relations (z : BranchTerms (B)) :
    ∃ b : BranchTerms (J), chartBranchPull I c hd he b - z ∈ branchRelations (B) := by
  obtain rfl : x = (f) y := c.over.symm
  have := stalk_regular (f) y
  exact exists_interior_pull I hi c hd he z

include hi in
theorem chartExtension_unique {ψ ψ' : BranchTerms (B) →+ C}
    (h : branchRelations (B) ≤ ψ.ker) (h' : branchRelations (B) ≤ ψ'.ker)
    (e : ψ.comp (chartBranchPull I c hd he) = ψ'.comp (chartBranchPull I c hd he)) :
    ψ = ψ' := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨b, hb⟩ := exists_chartBranchPull_mod_relations I hi c hd he z
  have e₁ := AddMonoidHom.mem_ker.mp (h hb)
  have e₂ := AddMonoidHom.mem_ker.mp (h' hb)
  rw [map_sub, sub_eq_zero] at e₁ e₂
  exact e₁.symm.trans ((DFunLike.congr_fun e b).trans e₂)

theorem descendPoint_chart (φ : BranchTerms (J) →+ C) (h : HasChartExtensions hd I φ)
    (ψ : BranchTerms (B) →+ C) (hψ : branchRelations (B) ≤ ψ.ker)
    (e : ψ.comp (chartBranchPull I c hd he) = φ) :
    (descendPoint hd I hi φ h).comp (chartInteriorPoint I hi c hd he) = ψ := by
  apply chartExtension_unique I hi c hd he _ hψ
  · rw [e]
    apply AddMonoidHom.ext
    intro b
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, chartInteriorPoint_pull,
      descendPoint_interiorPoint]
  · intro z hz
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
      AddMonoidHom.mem_ker.mp (chartInteriorPoint_relations I hi c hd he hz), map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
