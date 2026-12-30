/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePointedBranch

/-! # Finite families of branch functions in geometric coordinates -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture.Branch

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} {x : X} (I : X.IdealSheafData)

local notation "J" => I.stalkIdeal x

/-- Geometric coordinate at an interior branch. -/
def term (z : BranchTerms (J)) (q : Branch x) (h : q.val ∉ I.support) :
    K (X.residueField q.val) 1 :=
  (q.unitOfPrime q.prime q.point_prime).symm (z ⟨q.prime, (q.mem_support_iff I).not.mp h⟩)

theorem finite_terms (z : BranchTerms (J)) :
    Set.Finite {q : Branch x | ∃ h, term I z q h ≠ 0} := by
  classical
  have hf := (z.support.finite_toSet.image Subtype.val).preimage
    (prime_injective (x := x)).injOn
  apply hf.subset
  rintro q ⟨h, he⟩
  refine ⟨⟨q.prime, (q.mem_support_iff I).not.mp h⟩, DFinsupp.mem_support_iff.mpr ?_, rfl⟩
  intro e
  apply he
  rw [term, e, map_zero]

variable (a : ∀ q : Branch x, q.val ∉ I.support → K (X.residueField q.val) 1)

private def termValue (p : InteriorPrime (J)) : Additive (Kappa p.val)ˣ :=
  let q : Branch x := heightOnePrimeEquivCoheightOneGenerization x p.val
  let h := (Puncture.mem_support_iff I x p.val).not.mpr p.property
  q.unitOfPrime p.val rfl (a q h)

private theorem termValue_eq (q : Branch x) (h : q.val ∉ I.support) :
    termValue I a ⟨q.prime, (q.mem_support_iff I).not.mp h⟩ =
      q.unitOfPrime q.prime q.point_prime (a q h) := by
  suffices ∀ (p : HeightOnePrime (X.presheaf.stalk x))
      (e : heightOnePrimeEquivCoheightOneGenerization x p = q)
      (hp : ¬ (J) ≤ p.val.asIdeal),
      termValue I a ⟨p, hp⟩ = q.unitOfPrime p e (a q h) from
    this _ q.point_prime ((q.mem_support_iff I).not.mp h)
  intro p e hp
  subst q
  rfl

/-- Every finitely supported family of geometric coordinates is represented
by a branch family on the local ring. -/
theorem exists_terms (ha : Set.Finite {q : Branch x | ∃ h, a q h ≠ 0}) :
    ∃ b : BranchTerms (J), ∀ (q : Branch x) (h : q.val ∉ I.support), term I b q h = a q h := by
  classical
  have hf : {p : InteriorPrime (J) | termValue I a p ≠ 0}.Finite := by
    have h := ha.preimage
      (((heightOnePrimeEquivCoheightOneGenerization x).injective.comp
        (Subtype.val_injective (p := fun p => ¬ (J) ≤ p.val.asIdeal)))).injOn
    apply h.subset
    intro p hp
    refine ⟨(Puncture.mem_support_iff I x p.val).not.mpr p.property, fun e => hp ?_⟩
    let q : Branch x := heightOnePrimeEquivCoheightOneGenerization x p.val
    exact (congrArg (q.unitOfPrime p.val rfl) e).trans (map_zero _)
  let b : BranchTerms (J) :=
    ⟨termValue I a, Trunc.mk ⟨hf.toFinset.val,
      fun _ => or_iff_not_imp_right.mpr (fun h => hf.mem_toFinset.mpr h)⟩⟩
  refine ⟨b, fun q h => ?_⟩
  change (q.unitOfPrime q.prime q.point_prime).symm
    (termValue I a ⟨q.prime, (q.mem_support_iff I).not.mp h⟩) = a q h
  rw [termValue_eq, AddEquiv.symm_apply_apply]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture.Branch
