/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBranchModuli
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNormalizedPrincipal

/-! # Presentations with congruences on normalized branches

The branch presentation at conductor-adjusted depth maps isomorphically to
the original presentation. In the other direction the unadjusted normalized
depth gives a canonical quotient, with the same relations from the surface.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] (J : Ideal R)

section Refinement

variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [IsLocalRing R]
    {T : BranchModuli J} (h : T ≤ branchModuli J)

include h in
theorem reducedClass_ker :
    (reducedClass J T).ker = branchRelations J := by
  apply AddSubgroup.ext
  intro b
  rw [AddMonoidHom.mem_ker, reducedClass_eq_zero_iff]
  constructor
  · rintro ⟨c, hc, he⟩
    have e := congrArg (reduceProjection J h) he
    rw [reduceProjection_reduceWith, reduceProjection_reduceWith] at e
    change reduceBranches J c = reduceBranches J b at e
    have hb := congrArg (branchQuotientSum J) e
    rw [branchQuotientSum_reduceBranches, branchQuotientSum_reduceBranches] at hb
    exact (QuotientAddGroup.eq_zero_iff b).mp
      (hb.symm.trans ((QuotientAddGroup.eq_zero_iff c).mpr hc))
  · exact fun hb => ⟨b, hb, rfl⟩

/-- Any refinement of the induced branch congruences preserves the presented group. -/
def refineBranchEquiv : (BranchTerms J ⧸ branchRelations J) ≃+ ReducedClasses J T :=
  QuotientAddGroup.liftEquiv _ (reducedClass_surjective J T) (reducedClass_ker J h).symm

@[simp]
theorem refineBranchEquiv_mk (b : BranchTerms J) :
    refineBranchEquiv J h (QuotientAddGroup.mk b) = reducedClass J T b := rfl

@[simp]
theorem refineBranchEquiv_symm_reducedClass (b : BranchTerms J) :
    (refineBranchEquiv J h).symm (reducedClass J T b) = QuotientAddGroup.mk b :=
  (refineBranchEquiv J h).symm_apply_apply (QuotientAddGroup.mk b)

end Refinement

variable [HenselianLocalRing R]

/-- The normalized principal units at exactly the induced depth. -/
def normalizedModuli : BranchModuli J :=
  fun p => normalizedPrincipal p.val (normalizedDepth J p.val)

/-- The same filtration shifted separately by each conductor exponent. -/
def adjustedModuli : BranchModuli J :=
  fun p => normalizedPrincipal p.val (conductorDepth p.val + normalizedDepth J p.val)

theorem adjustedModuli_le_normalized : adjustedModuli J ≤ normalizedModuli J :=
  fun p => normalizedPrincipal_antitone p.val (Nat.le_add_left _ _)

attribute [local instance] IsRegularLocalRing.isDomain IsRegularLocalRing.uniqueFactorizationMonoid

variable [IsRegularLocalRing R] [IsNagataRing R] (hdim : ringKrullDim R = 2)

include hdim in
theorem adjustedModuli_le_branch : adjustedModuli J ≤ branchModuli J :=
  fun p => normalizedPrincipal_le_branchPrincipal J p.val hdim p.property le_rfl

include hdim in
theorem branchModuli_le_normalized : branchModuli J ≤ normalizedModuli J :=
  fun p => branchPrincipal_le_normalizedPrincipal J p.val hdim p.property

/-- The conductor-corrected normalized local quotients with admissible relations. -/
def adjustedBranchEquiv :
    (BranchTerms J ⧸ branchRelations J) ≃+ ReducedClasses J (adjustedModuli J) :=
  refineBranchEquiv J (adjustedModuli_le_branch J hdim)

/-- Class in the quotient at normalized depth without the conductor correction. -/
def branchToNormalized :
    (BranchTerms J ⧸ branchRelations J) →+ ReducedClasses J (normalizedModuli J) :=
  (classProjection J (branchModuli_le_normalized J hdim)).comp
    (refineBranchEquiv J (le_refl (branchModuli J))).toAddMonoidHom

@[simp]
theorem branchToNormalized_mk (b : BranchTerms J) :
    branchToNormalized J hdim (QuotientAddGroup.mk b) = reducedClass J (normalizedModuli J) b :=
  classProjection_reducedClass J (branchModuli_le_normalized J hdim) b

theorem branchToNormalized_surjective : Function.Surjective (branchToNormalized J hdim) :=
  (classProjection_surjective J (branchModuli_le_normalized J hdim)).comp
    (refineBranchEquiv J (le_refl (branchModuli J))).surjective

theorem branchToNormalized_comp_adjustedBranchEquiv :
    (branchToNormalized J hdim).comp (adjustedBranchEquiv J hdim).symm.toAddMonoidHom =
      classProjection J (adjustedModuli_le_normalized J) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨b, rfl⟩ := reducedClass_surjective J (adjustedModuli J) x
  change branchToNormalized J hdim ((adjustedBranchEquiv J hdim).symm
    (reducedClass J (adjustedModuli J) b)) = _
  rw [adjustedBranchEquiv, refineBranchEquiv_symm_reducedClass, branchToNormalized_mk,
    classProjection_reducedClass]

end AlgebraicGeometry.RingMilnor.Surface
