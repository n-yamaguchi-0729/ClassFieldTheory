/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureRelativeBoundary

/-! # A branch presentation for relative punctured cohomology

This presentation works on the Zariski germ at a codimension two
point of a normal integral noetherian scheme. Henselianity and
regularity are not needed. The relations are precisely the interior
residues of symbols satisfying every modulus condition. -/

@[expose] public section

noncomputable section

universe u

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

/-- Class of a finite family of functions on the interior branches. -/
def interiorGerm : BranchTerms (J) →+ Germ (N) x 1 :=
  (forgetPairs (N) x 1).comp (interiorLift hd I)

variable (hi : genericPoint X ∉ I.support)

include hi in
theorem interiorGerm_surjective : Function.Surjective (interiorGerm hd I) := by
  intro z
  obtain ⟨b, rfl⟩ := forgetPairs_surjective hd (N) 0 z
  obtain ⟨a, ha⟩ := exists_sub_diagonalSymbol hd I hi b
  refine ⟨interiorValue hd I (b - diagonalSymbol hd I hi a), ?_⟩
  rw [interiorGerm, AddMonoidHom.comp_apply, interiorLift_interiorValue hd I _ ha,
    map_sub, forgetPairs_diagonalSymbol, sub_zero]

include hi in
theorem interiorGerm_ker : (interiorGerm hd I).ker = branchRelations (J) := by
  ext b
  rw [AddMonoidHom.mem_ker, interiorGerm, AddMonoidHom.comp_apply,
    forgetPairs_eq_zero_iff_symbol hd I hi, mem_branchRelations_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨stalkFunctionEquiv x a, (noBoundary_diagonalSymbol_iff hd I hi a).mp ?_, ?_⟩
    · rw [ha]
      exact noBoundary_interiorLift hd I b
    · rw [← interiorValue_diagonalSymbol hd I hi, ha, interiorValue_interiorLift]
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := (stalkFunctionEquiv x).surjective z
    refine ⟨a, ?_⟩
    rw [← interiorValue_diagonalSymbol hd I hi]
    exact (interiorLift_interiorValue hd I _
      ((noBoundary_diagonalSymbol_iff hd I hi a).mpr hz)).symm

/-- Relative cohomology of degree one on the punctured germ. -/
def relativeGermEquiv : (BranchTerms (J) ⧸ branchRelations (J)) ≃+ Germ (N) x 1 :=
  QuotientAddGroup.liftEquiv _ (interiorGerm_surjective hd I hi) (interiorGerm_ker hd I hi).symm

theorem relativeGermEquiv_mk (b : BranchTerms (J)) :
    relativeGermEquiv hd I hi (QuotientAddGroup.mk b) = interiorGerm hd I b := rfl

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
