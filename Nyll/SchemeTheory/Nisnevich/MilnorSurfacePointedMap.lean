/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureBranchUnit
public import StacksFrontier.AlgebraicGeometry.Chow.RationalFunctions.Etale

/-! # Branches over a given branch in an étale chart -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture.Branch

open RingMilnor

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] {y : Y}

/-- The image branch under an étale morphism. -/
def map (q : Branch y) : Branch (f y) :=
  ⟨f q.val, q.property.1.map f.continuous, (coheight_eq_of_etale f q.val).trans q.property.2⟩

@[simp]
theorem map_val (q : Branch y) : (map f q).val = f q.val := rfl

/-- The extension of residue fields, written on Milnor K₁ and allowing
transport to a specified branch downstairs. -/
def pullUnit (q : Branch y) {p : Branch (f y)} (h : map f q = p) :
    K (X.residueField p.val) 1 →+ K (Y.residueField q.val) 1 := by
  subst p
  exact RingMilnor.map (f.residueFieldMap q.val).hom 1

@[simp]
theorem pullUnit_rfl (q : Branch y) :
    pullUnit f q rfl = RingMilnor.map (f.residueFieldMap q.val).hom 1 := rfl

theorem finite_map [IsNoetherian Y] (p : Branch (f y)) :
    Set.Finite {q : Branch y | map f q = p} := by
  refine ((f.finite_preimage_singleton p.val).preimage
    (f := fun q : Branch y => q.val) Subtype.val_injective.injOn).subset ?_
  intro q h
  exact congrArg Subtype.val (show map f q = p from h)

end AlgebraicGeometry.Scheme.Nisnevich.Puncture.Branch
