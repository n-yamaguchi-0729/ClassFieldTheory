/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceLocal
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNormalizedClasses

/-! # Relative local H² on normalized branches of a regular surface

With the conductor correction we get an isomorphism. Without it we
obtain a canonical surjection. Their composite is precisely reduction
of the local congruences, with no change in the Milnor relations. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck
attribute [local instance] IsRegularLocalRing.isDomain IsRegularLocalRing.uniqueFactorizationMonoid

open RingMilnor RingMilnor.Surface MilnorSupport

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] [HenselianLocalRing R] [IsNagataRing R]
    (hdim : ringKrullDim R = 2) (I : (Spec (.of R)).IdealSheafData)
    (hi : genericPoint (Spec (.of R)) ∉ I.support)

local notation "J" => modulusIdeal I
local notation "H" => PointH (relative (symbolsFunctor 2) I) (Subtype.val (closedPointOfLocal R)) 2

/-- Individual normalized principal units at the indicated precision have zero local class. -/
theorem surfaceBranchClass_normalized_eq_zero (p : InteriorPrime (J))
    {a : Additive (Kappa p.val)ˣ} {n : ℕ}
    (hn : conductorDepth p.val + normalizedDepth (J) p.val ≤ n)
    (ha : a ∈ normalizedPrincipal p.val n) :
    surfaceBranchClass hdim I hi (putBranch (J) p a) = 0 :=
  surfaceBranchClass_putBranch_eq_zero hdim I hi p
    (normalizedPrincipal_le_branchPrincipal (J) p.val hdim p.property hn ha)

/-- The conductor-adjusted normalized branch presentation computes local relative H². -/
def surfaceAdjustedEquiv : ReducedClasses (J) (adjustedModuli (J)) ≃+ (H) :=
  (adjustedBranchEquiv (J) hdim).symm.trans (surfaceBranchEquiv hdim I hi)

@[simp]
theorem surfaceAdjustedEquiv_reducedClass (b : BranchTerms (J)) :
    surfaceAdjustedEquiv hdim I hi (reducedClass (J) (adjustedModuli (J)) b) =
      surfaceBranchClass hdim I hi b := by
  rw [surfaceAdjustedEquiv, AddEquiv.trans_apply, adjustedBranchEquiv,
    refineBranchEquiv_symm_reducedClass]
  rfl

/-- The sum of branch classes defined on the normalized local quotients. -/
def surfaceAdjustedClass : ReducedTerms (J) (adjustedModuli (J)) →+ (H) :=
  (surfaceAdjustedEquiv hdim I hi).toAddMonoidHom.comp (QuotientAddGroup.mk' _)

theorem surfaceAdjustedClass_surjective :
    Function.Surjective (surfaceAdjustedClass hdim I hi) :=
  (surfaceAdjustedEquiv hdim I hi).surjective.comp (QuotientAddGroup.mk'_surjective _)

@[simp]
theorem surfaceAdjustedClass_reduceWith (b : BranchTerms (J)) :
    surfaceAdjustedClass hdim I hi (reduceWith (J) (adjustedModuli (J)) b) =
      surfaceBranchClass hdim I hi b :=
  surfaceAdjustedEquiv_reducedClass hdim I hi b

theorem surfaceAdjustedClass_ker :
    (surfaceAdjustedClass hdim I hi).ker =
      (branchRelations (J)).map (reduceWith (J) (adjustedModuli (J))) := by
  apply AddSubgroup.ext
  intro b
  change (surfaceAdjustedEquiv hdim I hi) (QuotientAddGroup.mk b) = 0 ↔ _
  rw [map_eq_zero_iff _ (surfaceAdjustedEquiv hdim I hi).injective,
    QuotientAddGroup.eq_zero_iff]

/-- Projection of relative cohomology to the quotient with unadjusted normalized depth. -/
def surfaceToNormalized : (H) →+ ReducedClasses (J) (normalizedModuli (J)) :=
  (branchToNormalized (J) hdim).comp (surfaceBranchEquiv hdim I hi).symm.toAddMonoidHom

theorem surfaceToNormalized_surjective : Function.Surjective (surfaceToNormalized hdim I hi) :=
  (branchToNormalized_surjective (J) hdim).comp (surfaceBranchEquiv hdim I hi).symm.surjective

@[simp]
theorem surfaceToNormalized_branchClass (b : BranchTerms (J)) :
    surfaceToNormalized hdim I hi (surfaceBranchClass hdim I hi b) =
      reducedClass (J) (normalizedModuli (J)) b := by
  let e := surfaceBranchEquiv hdim I hi
  change branchToNormalized (J) hdim (e.symm (e (QuotientAddGroup.mk b))) = _
  rw [AddEquiv.symm_apply_apply, branchToNormalized_mk]

theorem surfaceToNormalized_comp_surfaceAdjustedEquiv :
    (surfaceToNormalized hdim I hi).comp (surfaceAdjustedEquiv hdim I hi).toAddMonoidHom =
      classProjection (J) (adjustedModuli_le_normalized (J)) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨b, rfl⟩ := reducedClass_surjective (J) (adjustedModuli (J)) x
  change surfaceToNormalized hdim I hi
    (surfaceAdjustedEquiv hdim I hi (reducedClass (J) (adjustedModuli (J)) b)) = _
  rw [surfaceAdjustedEquiv_reducedClass, surfaceToNormalized_branchClass,
    classProjection_reducedClass]

end AlgebraicGeometry.Scheme.Nisnevich
