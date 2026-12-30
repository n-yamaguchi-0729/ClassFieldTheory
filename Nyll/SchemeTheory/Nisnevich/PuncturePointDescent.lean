/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureChartPoint

/-! # Descent of branch characters to local cohomology

A homomorphism on interior functions descends to the degree-two
local group if and only if it extends to the branches of every
affine pointed étale chart and these extensions kill the ordinary
branch relations there. The extensions need no additional coherence. -/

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

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)
    (I : X.IdealSheafData)

local notation "M" => absolute (symbolsFunctor 2) X
local notation "N" => relative (symbolsFunctor 2) I
local notation "ι" => kernel.ι (reduce (symbolsFunctor 2) I)
local notation "η" => genericPoint X
local notation "R" => X.presheaf.stalk x
local notation "J" => I.stalkIdeal x

variable {C : Type v} [AddCommGroup C] (hi : genericPoint X ∉ I.support)
    (φ : BranchTerms (I.stalkIdeal x) →+ C)

/-- Extension of a branch homomorphism to each affine pointed étale chart. -/
def HasChartExtensions : Prop :=
  ∀ (P : X.Etale) [IsAffine P.left] [IsIntegral P.left] [IsNoetherian P.left] [IsNormal P.left]
    (y : P.left) (c : PointExcision (schemeMap P) x y) (he : coheight y = 2),
      ∃ ψ : BranchTerms ((I.comap (schemeMap P)).stalkIdeal y) →+ C,
        branchRelations ((I.comap (schemeMap P)).stalkIdeal y) ≤ ψ.ker ∧
          ψ.comp (chartBranchPull I c hd he) = φ

include hi in
theorem HasChartExtensions.ker_le (h : HasChartExtensions hd I φ) :
    (interiorPoint hd I).ker ≤ φ.ker := by
  intro b hb
  obtain ⟨P, hA, hI, hN, ho, y, c, he, e⟩ :=
    exists_affine_chart_of_interiorPoint_eq_zero hd I hi b hb
  obtain ⟨ψ, hψ, hφ⟩ := h P y c he
  rw [← hφ, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
  exact hψ e

variable [IsRegularLocalRing (X.presheaf.stalk x)]

/-- The homomorphism on local cohomology determined by the branch character. -/
def descendPoint (h : HasChartExtensions hd I φ) : PointH (N) x 2 →+ C :=
  (interiorPoint hd I).liftOfSurjective (interiorPoint_surjective hd I hi)
    ⟨φ, h.ker_le hd I hi φ⟩

theorem descendPoint_interiorPoint (h : HasChartExtensions hd I φ) (b : BranchTerms (J)) :
    descendPoint hd I hi φ h (interiorPoint hd I b) = φ b :=
  let e := interiorPoint_surjective hd I hi
  (interiorPoint hd I).liftOfRightInverse_comp_apply
    (Function.surjInv e) (Function.rightInverse_surjInv e) ⟨φ, h.ker_le hd I hi φ⟩ b

theorem descendPoint_unique (h : HasChartExtensions hd I φ) (g : PointH (N) x 2 →+ C)
    (hg : g.comp (interiorPoint hd I) = φ) : g = descendPoint hd I hi φ h := by
  apply AddMonoidHom.ext
  intro a
  obtain ⟨b, rfl⟩ := interiorPoint_surjective hd I hi a
  rw [descendPoint_interiorPoint]
  exact DFunLike.congr_fun hg b

include hi in
theorem hasChartExtensions_iff :
    HasChartExtensions hd I φ ↔ ∃ g : PointH (N) x 2 →+ C, g.comp (interiorPoint hd I) = φ := by
  constructor
  · intro h
    exact ⟨descendPoint hd I hi φ h, AddMonoidHom.ext (descendPoint_interiorPoint hd I hi φ h)⟩
  · rintro ⟨g, rfl⟩ P _ _ _ _ y c he
    refine ⟨g.comp (chartInteriorPoint I hi c hd he), ?_, ?_⟩
    · intro b hb
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
        AddMonoidHom.mem_ker.mp (chartInteriorPoint_relations I hi c hd he hb), map_zero]
    · apply AddMonoidHom.ext
      intro b
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, chartInteriorPoint_pull,
        AddMonoidHom.comp_apply]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
