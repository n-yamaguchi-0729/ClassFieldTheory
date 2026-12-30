/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceOpenResidue

/-! # Restricting branch characters to an open chart

The open immersion identifies the two groups of branch relations.
Consequently an ambient character that kills the relations restricts
to a character with the same property on the chart.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal

variable {X Y Z : Scheme.{u}} [IsIntegral Y] [IsIntegral Z] [IsNoetherian Y] [IsNoetherian Z]
    [IsNormal Y] [IsNormal Z] (i : Y ⟶ Z) [IsOpenImmersion i]

section Open

variable (y : Y) (I : Z.IdealSheafData)

local notation "B" => IdealSheafData.stalkIdeal (I.comap i) y
local notation "J" => I.stalkIdeal (i y)
local notation "E" => symbolsEquiv (openFieldEquiv i) 2

theorem openTermsEquiv_relations_iff (b : BranchTerms (J)) :
    openTermsEquiv i y I b ∈ branchRelations (B) ↔ b ∈ branchRelations (J) := by
  rw [mem_branchRelations_iff, mem_branchRelations_iff]
  constructor
  · rintro ⟨a, ha, e⟩
    obtain ⟨t, rfl⟩ := (stalkFunctionEquiv y).surjective a
    obtain ⟨u, rfl⟩ := (E).surjective t
    refine ⟨_, (open_mem_modulusMap_iff i y I u).mp ha, (openTermsEquiv i y I).injective ?_⟩
    rwa [openTermsEquiv_restrictResidues]
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨u, rfl⟩ := (stalkFunctionEquiv (i y)).surjective a
    exact ⟨_, (open_mem_modulusMap_iff i y I u).mpr ha,
      (openTermsEquiv_restrictResidues i y I u).symm⟩

theorem openTermsEquiv_symm_relations_iff (b : BranchTerms (B)) :
    (openTermsEquiv i y I).symm b ∈ branchRelations (J) ↔ b ∈ branchRelations (B) := by
  rw [← openTermsEquiv_relations_iff i y I, AddEquiv.apply_symm_apply]

omit [IsIntegral Y] [IsIntegral Z] [IsNoetherian Z] [IsNormal Z] in
theorem changeTerms_symm_relations_iff {D L : Y.IdealSheafData} (e : D = L)
    (b : BranchTerms (L.stalkIdeal y)) :
    (changeTerms y e).symm b ∈ branchRelations (D.stalkIdeal y) ↔
      b ∈ branchRelations (L.stalkIdeal y) := by
  subst L
  rfl

end Open

variable (g : Z ⟶ X) (f : Y ⟶ X) (e : i ≫ g = f) (y : Y) (D : X.IdealSheafData)

local notation "B" => IdealSheafData.stalkIdeal (D.comap f) y
local notation "J" => IdealSheafData.stalkIdeal (D.comap g) (i y)

theorem openTermsOver_symm_relations_iff (b : BranchTerms (B)) :
    (openTermsOver i g f e y D).symm b ∈ branchRelations (J) ↔ b ∈ branchRelations (B) := by
  rw [openTermsOver, AddEquiv.symm_trans_apply, openTermsEquiv_symm_relations_iff,
    changeTerms_symm_relations_iff]

theorem openTermsOver_symm_relations {b : BranchTerms (B)} (hb : b ∈ branchRelations (B)) :
    (openTermsOver i g f e y D).symm b ∈ branchRelations (J) :=
  (openTermsOver_symm_relations_iff i g f e y D b).mpr hb

variable {C : Type v} [AddCommGroup C]

/-- Restrict an ambient branch character along the given open immersion. -/
def restrictBranchCharacter (e : i ≫ g = f) (y : Y) (D : X.IdealSheafData)
    (ψ : BranchTerms ((D.comap g).stalkIdeal (i y)) →+ C) :
    BranchTerms ((D.comap f).stalkIdeal y) →+ C :=
  ψ.comp (openTermsOver i g f e y D).symm.toAddMonoidHom

theorem restrictBranchCharacter_relations (ψ : BranchTerms (J) →+ C)
    (hψ : branchRelations (J) ≤ ψ.ker) :
    branchRelations (B) ≤ (restrictBranchCharacter i g f e y D ψ).ker :=
  fun _ hb => hψ (openTermsOver_symm_relations i g f e y D hb)

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
