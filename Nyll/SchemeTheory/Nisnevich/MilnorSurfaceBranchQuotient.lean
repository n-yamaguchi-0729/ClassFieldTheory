/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBranches

/-! # Quotients by principal units on the individual branches

The simultaneous congruence relations already impose each branch's
own principal-unit relations. Thus taking these local quotients first
leaves the surface group unchanged.
-/

@[expose] public section

noncomputable section

universe u

open Stacks.Chow
open scoped DirectSum

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] (J : Ideal R)

/-- The family of local function groups modulo the branch congruences. -/
abbrev BranchQuotients :=
  ⨁ p : InteriorPrime J, Additive (Kappa p.val)ˣ ⧸ branchPrincipal J p.val

/-- Reduce by the principal units independently at every branch. -/
def reduceBranches : BranchTerms J →+ BranchQuotients J :=
  DirectSum.map fun p : InteriorPrime J => QuotientAddGroup.mk' (branchPrincipal J p.val)

theorem reduceBranches_surjective : Function.Surjective (reduceBranches J) :=
  (DirectSum.map_surjective _).mpr (fun _ => QuotientAddGroup.mk'_surjective _)

variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [IsLocalRing R]

/-- The class supported on a single branch descends to the local quotient. -/
def branchQuotientClass (p : InteriorPrime J) :
    (Additive (Kappa p.val)ˣ ⧸ branchPrincipal J p.val) →+ BranchTerms J ⧸ branchRelations J :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (putBranch J p))
    (fun _ ha => (QuotientAddGroup.eq_zero_iff _).mpr (putBranch_mem_relations J p ha))

@[simp]
theorem branchQuotientClass_mk (p : InteriorPrime J) (a : Additive (Kappa p.val)ˣ) :
    branchQuotientClass J p (QuotientAddGroup.mk a) = QuotientAddGroup.mk (putBranch J p a) :=
  rfl

open scoped Classical in
/-- Sum the classes of all branches. -/
def branchQuotientSum : BranchQuotients J →+ BranchTerms J ⧸ branchRelations J :=
  DirectSum.toAddMonoid (branchQuotientClass J)

theorem branchQuotientSum_comp_reduceBranches :
    (branchQuotientSum J).comp (reduceBranches J) = QuotientAddGroup.mk' (branchRelations J) := by
  classical
  apply DirectSum.addHom_ext
  intro p a
  rw [AddMonoidHom.comp_apply, reduceBranches, DirectSum.map_of,
    branchQuotientSum, DirectSum.toAddMonoid_of, ← putBranch_eq_of J p a]
  rfl

@[simp]
theorem branchQuotientSum_reduceBranches (a : BranchTerms J) :
    branchQuotientSum J (reduceBranches J a) = QuotientAddGroup.mk a :=
  DFunLike.congr_fun (branchQuotientSum_comp_reduceBranches J) a

theorem branchQuotientSum_surjective : Function.Surjective (branchQuotientSum J) := by
  intro b
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective b
  exact ⟨reduceBranches J a, branchQuotientSum_reduceBranches J a⟩

theorem branchQuotientSum_ker :
    (branchQuotientSum J).ker = (branchRelations J).map (reduceBranches J) := by
  apply le_antisymm
  · intro b hb
    obtain ⟨a, rfl⟩ := reduceBranches_surjective J b
    rw [AddMonoidHom.mem_ker, branchQuotientSum_reduceBranches, QuotientAddGroup.eq_zero_iff] at hb
    exact ⟨a, hb, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    rw [AddMonoidHom.mem_ker, branchQuotientSum_reduceBranches, QuotientAddGroup.eq_zero_iff]
    exact ha

/-- The two presentations with and without reducing by local principal units. -/
def branchQuotientEquiv :
    (BranchQuotients J ⧸ (branchRelations J).map (reduceBranches J)) ≃+
      BranchTerms J ⧸ branchRelations J :=
  QuotientAddGroup.liftEquiv _ (branchQuotientSum_surjective J) (branchQuotientSum_ker J).symm

@[simp]
theorem branchQuotientEquiv_mk (b : BranchQuotients J) :
    branchQuotientEquiv J (QuotientAddGroup.mk b) = branchQuotientSum J b := rfl

end AlgebraicGeometry.RingMilnor.Surface
