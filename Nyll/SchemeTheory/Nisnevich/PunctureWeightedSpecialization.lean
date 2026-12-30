/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedGeometric

/-! # Residue compatibility for symbols on a regular codimension-two germ -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal
attribute [local instance] IsRegularLocalRing.uniqueFactorizationMonoid

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)

local notation "M" n:max => absolute (symbolsFunctor (n + 2)) X
local notation "R" => X.presheaf.stalk x
variable [IsRegularLocalRing (X.presheaf.stalk x)]

namespace Weighted

open LocalConiveau (flagGerm flagGerm_surjective surfaceEquiv surfaceEquiv_flagGerm)

open Stacks.Chow

attribute [local instance] isIntegral_integralComponentAt
open LocalConiveau (milnorResidue immediate_of_coheight closureStalk)

variable (p : Branch x)
omit [IsIntegral X] [IsNormal X] [IsNoetherian X] [IsRegularLocalRing (X.presheaf.stalk x)] in
include hd in
theorem immediate_branch : IsImmediateSpecialization p.val x :=
  immediate_of_coheight (r := 1) p.property.2 hd p.property.1

theorem residue_symbolPoint
    (h : IsDiscreteValuationRing (closureStalk (immediate_branch hd p)) ∨
    (IsNagataScheme X ∧ n ≤ 1)) (b : K (X.residueField p.val) (n + 1)) :
    letI := p.dvr
    LocalConiveau.residue (r := 1) hd p (M n) 1 ((codimOneResidueEquiv p.val (n + 1)).symm b) =
      symbolPoint hd n (milnorResidue (immediate_branch hd p) n b) := by
  obtain ⟨u, rfl⟩ := (heightOnePrimeEquivCoheightOneGenerization x).surjective p
  let : IsDiscreteValuationRing (X.presheaf.stalk (pointOfHeightOnePrime u)) :=
    Branch.dvr (heightOnePrimeEquivCoheightOneGenerization x u)
  let a := (codimOneResidueEquiv (pointOfHeightOnePrime u) (n + 1)).symm b
  have he : codimOneResidueEquiv (pointOfHeightOnePrime u) (n + 1) a = b :=
    AddEquiv.apply_symm_apply _ _
  refine Eq.trans ?_ (congrArg (fun t => symbolPoint hd n
    (milnorResidue (LocalConiveau.primeImmediate hd u) n t)) he)
  rcases h with hv | ⟨hX, hn⟩
  · have : IsDiscreteValuationRing
        ((integralComponentAt (pointOfHeightOnePrime u)).subscheme.presheaf.stalk
          (closurePointOfHeightOnePrime u)) := hv
    have : IsDiscreteValuationRing (X.presheaf.stalk x ⧸ u.val.asIdeal) :=
      IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
        (quotEquivStalkClosurePointOfHeightOnePrime u).symm
    exact residue_regular_prime hd u a
  exact residue_low_prime hd u hX hn a

end Weighted

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
