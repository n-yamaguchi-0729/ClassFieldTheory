/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBranchComparison
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePresentation
public import Nyll.SchemeTheory.Nisnevich.SurfaceRelative
public import Nyll.SchemeTheory.Nisnevich.SurfacePoint

/-! # Relative Milnor cohomology of a regular local surface

Puncturing the spectrum of a henselian local surface identifies the top
local group with the cokernel of the admissible tame residues on the
interior prime divisors. In this presentation each branch separately
kills the principal units for the induced modulus. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck
attribute [local instance] IsRegularLocalRing.isDomain IsRegularLocalRing.uniqueFactorizationMonoid
attribute [local instance] punctured_noetherian punctured_regular_normal

open RingMilnor RingMilnor.Surface MilnorSupport

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)
    (I : (Spec (.of R)).IdealSheafData)

local notation "Y" => puncturedSpectrum R
local notation "j" => puncturedSpectrumInclusion R
local notation "M" => I.comap (j)
local notation "J" => modulusIdeal I
local notation "z" => closedPointOfLocal R
local notation "hd" => height_generic_punctured R hdim

theorem punctured_separated (R : Type u) [CommRing R] [IsLocalRing R] :
    (puncturedSpectrum R).IsSeparated :=
  ⟨by rw [← Limits.terminal.comp_from (puncturedSpectrumInclusion R)]; infer_instance⟩

attribute [local instance] punctured_separated

section Puncture

variable [IsIntegral (puncturedSpectrum R)] [IsNoetherian (puncturedSpectrum R)]
    (hM : genericPoint (puncturedSpectrum R) ∉ (I.comap (puncturedSpectrumInclusion R)).support)

/-- The cohomology of the puncture in terms of the branches of the local spectrum. -/
def puncturedRelativeEquiv :
    (BranchTerms (J) ⧸ branchRelations (J)) ≃+
      Sheaf.H.{u + 1} (relative (symbolsFunctor 2) (M)) 1 :=
  (puncturedBranchQuotientEquiv hdim I).symm.trans
    (relativeInteriorCohomologyEquiv (hd) (M) hM 1)

theorem puncturedRelativeEquiv_mk (b : BranchTerms (J)) :
    puncturedRelativeEquiv hdim I hM (QuotientAddGroup.mk b) =
      localToGlobal (relative (symbolsFunctor 2) (M)) 1
        ((relativeSupportEquiv (hd) (M) hM 1).symm (0, (puncturedInteriorEquiv hdim I).symm b)) :=
  rfl

end Puncture

variable [HenselianLocalRing R] (hi : genericPoint (Spec (.of R)) ∉ I.support)

local notation "L" => henselianRelativePunctureEquiv (z)
  (Eq.symm (punctured_singleton_local R)) (Iso.refl _) (symbolsFunctor 2) I 0
local notation "H" => PointH (relative (symbolsFunctor 2) I) (Subtype.val (z)) 2

include hdim hi in
/-- Relative cohomology with support at the closed point in terms of interior branches. -/
def surfaceBranchEquiv : (BranchTerms (J) ⧸ branchRelations (J)) ≃+ (H) := by
  let := punctured_regular_integral hdim
  exact (puncturedRelativeEquiv hdim I (punctured_generic_notMem hi)).trans (L).symm

/-- The sum of the classes of the interior rational functions. -/
def surfaceBranchClass : BranchTerms (J) →+ (H) :=
  (surfaceBranchEquiv hdim I hi).toAddMonoidHom.comp (QuotientAddGroup.mk' _)

theorem surfaceBranchClass_punctured [IsIntegral (puncturedSpectrum R)] (b : BranchTerms (J)) :
    (L) (surfaceBranchClass hdim I hi b) =
      puncturedRelativeEquiv hdim I (punctured_generic_notMem hi) (QuotientAddGroup.mk b) :=
  (L).apply_symm_apply _

theorem surfaceBranchClass_surjective : Function.Surjective (surfaceBranchClass hdim I hi) :=
  (surfaceBranchEquiv hdim I hi).surjective.comp (QuotientAddGroup.mk'_surjective _)

theorem surfaceBranchClass_eq_zero_iff (b : BranchTerms (J)) :
    surfaceBranchClass hdim I hi b = 0 ↔ b ∈ branchRelations (J) := by
  change (surfaceBranchEquiv hdim I hi) (QuotientAddGroup.mk b) = 0 ↔ _
  rw [map_eq_zero_iff _ (surfaceBranchEquiv hdim I hi).injective, QuotientAddGroup.eq_zero_iff]

theorem surfaceBranchClass_ker :
    (surfaceBranchClass hdim I hi).ker = branchRelations (J) :=
  AddSubgroup.ext (fun b => surfaceBranchClass_eq_zero_iff hdim I hi b)

theorem surfaceBranchClass_exact :
    Function.Exact (((restrictResidues (J)).comp (residues R)).comp (modulusMap (J) 2).ker.subtype)
      (surfaceBranchClass hdim I hi) := by
  intro b
  rw [surfaceBranchClass_eq_zero_iff, mem_branchRelations_iff]
  exact ⟨fun ⟨a, ha, hab⟩ => ⟨⟨a, ha⟩, hab⟩, fun ⟨a, hab⟩ => ⟨a, a.property, hab⟩⟩

/-- Each individual branch class vanishes on principal units for the induced modulus. -/
theorem surfaceBranchClass_putBranch_eq_zero (p : InteriorPrime (J))
    {a : Additive (Kappa p.val)ˣ} (ha : a ∈ branchPrincipal (J) p.val) :
    surfaceBranchClass hdim I hi (putBranch (J) p a) = 0 :=
  (surfaceBranchClass_eq_zero_iff hdim I hi _).mpr (putBranch_mem_relations (J) p ha)

/-- One can impose the congruences at all branches before taking the global relations. -/
def surfaceReducedBranchEquiv :
    (BranchQuotients (J) ⧸ (branchRelations (J)).map (reduceBranches (J))) ≃+ (H) :=
  (branchQuotientEquiv (J)).trans (surfaceBranchEquiv hdim I hi)

/-- Sum the interior classes of the local congruence quotients. -/
def surfaceReducedBranchClass : BranchQuotients (J) →+ (H) :=
  (surfaceBranchEquiv hdim I hi).toAddMonoidHom.comp (branchQuotientSum (J))

theorem surfaceReducedBranchClass_surjective :
    Function.Surjective (surfaceReducedBranchClass hdim I hi) :=
  (surfaceBranchEquiv hdim I hi).surjective.comp (branchQuotientSum_surjective (J))

@[simp]
theorem surfaceReducedBranchClass_reduce (b : BranchTerms (J)) :
    surfaceReducedBranchClass hdim I hi (reduceBranches (J) b) =
      surfaceBranchClass hdim I hi b := by
  rw [surfaceReducedBranchClass, AddMonoidHom.comp_apply, branchQuotientSum_reduceBranches]
  rfl

end AlgebraicGeometry.Scheme.Nisnevich
