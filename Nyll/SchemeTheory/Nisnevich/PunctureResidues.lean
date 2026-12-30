/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureGeneration
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceStalk
public import Nyll.SchemeTheory.Nisnevich.DivisorResidue

/-! # The Gersten differential from supported germs

For Milnor K₂ the local groups of the branches are residue-field
units. In these coordinates the kernel of forgetting supports is
the image of the differential on the fraction field of the stalk. -/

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
open RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)

local notation "M" => absolute (symbolsFunctor 2) X
local notation "R" => X.presheaf.stalk x

/-- The geometric components of a supported germ. -/
def divisorEquiv : PairGerm (M) x 1 ≃+ StalkDivisors x :=
  (branchEquiv hd (M) 1).symm.trans (DirectSum.congrAddEquiv fun p => by
    letI := p.dvr
    exact codimOneResidueEquiv p.val 1)

theorem divisorEquiv_apply (c : PairGerm (M) x 1) (p : Branch x) :
    letI := p.dvr
    divisorEquiv hd c p = codimOneResidueEquiv p.val 1 (component p hd (M) 1 c) := by
  let := p.dvr
  exact congrArg (codimOneResidueEquiv p.val 1) (branchEquiv_symm_apply hd c p)

/-- Pass from support classes to residues at height-one primes of the local ring. -/
def residueEquiv : PairGerm (M) x 1 ≃+ Residues (R) :=
  (divisorEquiv hd).trans (stalkDivisorEquiv x)

theorem residueEquiv_pairSection (P : Pair x) (s : (M).obj.obj (op (testObj P.lower))) :
    residueEquiv hd (pairClass (M) P 1 (pairSection (M) P s)) =
      residues (R) (stalkFunctionEquiv x
        (milnorGenericEquiv X 2 (genericSection (M) P.lower P.generic s))) := by
  change stalkDivisorEquiv x (divisorEquiv hd (pairClass (M) P 1 (pairSection (M) P s))) = _
  apply stalkDivisorEquiv_residues
  intro p
  let := p.dvr
  rw [divisorEquiv_apply, component_pairSection]
  refine Eq.trans ?_ (codimOneResidueEquiv_milnor p.val (n := 1)
    (milnorGenericEquiv X 2 (genericSection (M) P.lower P.generic s)))
  exact congrArg (fun z => codimOneResidueEquiv p.val 1 (codimOneBoundary (M) p.val z))
    ((milnorGenericEquiv X 2).symm_apply_apply _).symm

omit [IsNoetherian X] [IsNormal X] in
include hd in
theorem exists_pairSection (c : PointH F (genericPoint X) 0) :
    ∃ (P : Pair x) (s : F.obj.obj (op (testObj P.lower))),
      genericSection F P.lower P.generic s = c := by
  obtain ⟨U, h, b, rfl⟩ := exists_genericSection c
  let P : Pair x := ⟨⊤, U ⊓ awayPoint x, trivial,
    ⟨h, (generic_mem hd (U := ⊤) trivial).2⟩, inf_le_inf_right _ le_top⟩
  have i : P.lower ≤ U := inf_le_left
  exact ⟨P, F.obj.map (testMap i).op b, genericSection_res P.generic i b⟩

theorem residueEquiv_ker :
    (forgetPairs (M) x 1).ker.map (residueEquiv hd).toAddMonoidHom =
      (residues (R)).range := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨P, s, rfl⟩ := (forgetPairs_eq_zero_iff hd a).mp ha
    exact ⟨_, (residueEquiv_pairSection hd P s).symm⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨c, rfl⟩ := (stalkFunctionEquiv x).surjective a
    obtain ⟨d, rfl⟩ := (milnorGenericEquiv X 2).surjective c
    obtain ⟨P, s, rfl⟩ := exists_pairSection hd d
    exact ⟨_, (forgetPairs_eq_zero_iff hd _).mpr ⟨P, s, rfl⟩, residueEquiv_pairSection hd P s⟩

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
