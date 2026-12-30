/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePointedTerms

/-! # Branch functions in geometric coordinates

The summand for an interior prime of the local ring is equivalently
the Milnor K₁ group of the corresponding residue field on the
scheme. We give coordinate projections and inclusions in this form. -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}

open scoped DirectSum
open Stacks.Chow RingMilnor RingMilnor.Surface

namespace Branch

variable (I : X.IdealSheafData) (p : Branch x) (h : p.val ∉ I.support)

local notation "J" => I.stalkIdeal x

/-- Projection to a branch, in the residue field of its generic point. -/
def termHom : BranchTerms (J) →+ K (X.residueField p.val) 1 where
  toFun b := term I b p h
  map_zero' := by rw [term, DFinsupp.zero_apply, map_zero]
  map_add' a b := by rw [term, term, term, DFinsupp.add_apply, map_add]

/-- Inclusion of a branch function written in geometric coordinates. -/
def putTerm : K (X.residueField p.val) 1 →+ BranchTerms (J) :=
  (putBranch (J) ⟨p.prime, (p.mem_support_iff I).not.mp h⟩).comp
    (p.unitOfPrime p.prime p.point_prime).toAddMonoidHom

theorem termHom_apply (b : BranchTerms (J)) : termHom I p h b = term I b p h := rfl

theorem putTerm_apply (a : K (X.residueField p.val) 1) :
    putTerm I p h a = putBranch (J) ⟨p.prime, (p.mem_support_iff I).not.mp h⟩
      (p.unitOfPrime p.prime p.point_prime a) := rfl

theorem term_putTerm (a : K (X.residueField p.val) 1) :
    term I (putTerm I p h a) p h = a := by
  rw [term, putTerm_apply, putBranch_apply, AddEquiv.symm_apply_apply]

theorem term_putTerm_ne (q : Branch x) (hq : q.val ∉ I.support) (e : p ≠ q)
    (a : K (X.residueField p.val) 1) : term I (putTerm I p h a) q hq = 0 := by
  have ne : (⟨p.prime, (p.mem_support_iff I).not.mp h⟩ : InteriorPrime (J)) ≠
      ⟨q.prime, (q.mem_support_iff I).not.mp hq⟩ :=
    fun eq => e (prime_injective (congrArg Subtype.val eq))
  rw [term, putTerm_apply, putBranch_apply_ne _ ne, map_zero]

theorem term_ext {a b : BranchTerms (J)}
    (e : ∀ (q : Branch x) (hq : q.val ∉ I.support), term I a q hq = term I b q hq) : a = b := by
  apply DFinsupp.ext
  rintro ⟨r, hr⟩
  obtain ⟨q₀, rfl⟩ := (heightOnePrimeEquivCoheightOneGenerization x).symm.surjective r
  let q : Branch x := q₀
  exact (q.unitOfPrime q.prime q.point_prime).symm.injective
    (e q ((q.mem_support_iff I).not.mpr hr))

theorem hom_ext {C : Type v} [AddCommGroup C] {φ ψ : BranchTerms (J) →+ C}
    (e : ∀ (q : Branch x) (hq : q.val ∉ I.support) a,
      φ (putTerm I q hq a) = ψ (putTerm I q hq a)) : φ = ψ := by
  classical
  apply DirectSum.addHom_ext
  rintro ⟨r, hr⟩ b
  rw [← putBranch_eq_of (J)]
  obtain ⟨q₀, rfl⟩ := (heightOnePrimeEquivCoheightOneGenerization x).symm.surjective r
  let q : Branch x := q₀
  obtain ⟨a, rfl⟩ := (q.unitOfPrime q.prime q.point_prime).surjective b
  exact e q ((q.mem_support_iff I).not.mpr hr) a

end Branch

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
