/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBranchQuotient

/-! # Detecting relations by branchwise congruences -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] (J : Ideal R)

theorem reduceBranches_eq_zero_iff (b : BranchTerms J) :
    reduceBranches J b = 0 ↔ ∀ p, b p ∈ branchPrincipal J p.val := by
  constructor
  · exact fun h p => (QuotientAddGroup.eq_zero_iff (b p)).mp (DFunLike.congr_fun h p)
  · exact fun h => DFinsupp.ext fun p => (QuotientAddGroup.eq_zero_iff (b p)).mpr (h p)

variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [IsLocalRing R]

theorem mem_branchRelations_of_forall (b : BranchTerms J)
    (h : ∀ p, b p ∈ branchPrincipal J p.val) : b ∈ branchRelations J := by
  apply (QuotientAddGroup.eq_zero_iff b).mp
  rw [← branchQuotientSum_reduceBranches J, (reduceBranches_eq_zero_iff J b).mpr h, map_zero]

theorem sub_mem_branchRelations_of_forall (b c : BranchTerms J)
    (h : ∀ p, b p - c p ∈ branchPrincipal J p.val) : b - c ∈ branchRelations J :=
  mem_branchRelations_of_forall J _ h

end AlgebraicGeometry.RingMilnor.Surface
