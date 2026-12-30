/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceLocal
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNatural
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBranchTransition

/-! # The relative local class under a change of modulus

The class of a branch function is preserved under relaxation.
Its image in absolute cohomology is the order on the branch,
including when the branch is singular. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck
attribute [local instance] IsRegularLocalRing.isDomain IsRegularLocalRing.uniqueFactorizationMonoid
attribute [local instance] punctured_noetherian punctured_regular_normal punctured_separated

open RingMilnor RingMilnor.Surface MilnorSupport

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)
    {I J : (Spec (.of R)).IdealSheafData}

local notation "Y" => puncturedSpectrum R
local notation "j" => puncturedSpectrumInclusion R
local notation "F" => symbolsFunctor 2
local notation "z" => closedPointOfLocal R
local notation "hd" => height_generic_punctured R hdim

section Puncture

variable [IsIntegral (puncturedSpectrum R)] [IsNoetherian (puncturedSpectrum R)]
    (hi : genericPoint (puncturedSpectrum R) ∉ (I.comap (puncturedSpectrumInclusion R)).support)
    (hj : genericPoint (puncturedSpectrum R) ∉ (J.comap (puncturedSpectrumInclusion R)).support)

theorem puncturedRelativeEquiv_relax (i : I ≤ J) (b : BranchTerms (modulusIdeal I)) :
    Sheaf.H.map (relax (F) (IdealSheafData.comap_mono (j) i)) 1
        (puncturedRelativeEquiv hdim I hi (QuotientAddGroup.mk b)) =
      puncturedRelativeEquiv hdim J hj
        (QuotientAddGroup.mk (relaxBranches (modulusIdeal_mono i) b)) := by
  obtain ⟨c, rfl⟩ := (puncturedInteriorEquiv hdim I).surjective b
  rw [← puncturedInteriorEquiv_relax hdim i, puncturedRelativeEquiv, puncturedRelativeEquiv,
    AddEquiv.trans_apply, AddEquiv.trans_apply,
    ← puncturedBranchQuotientEquiv_mk, ← puncturedBranchQuotientEquiv_mk,
    AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  exact relativeInteriorCohomologyEquiv_relax (hd) hi hj (IdealSheafData.comap_mono (j) i) 1 c

theorem puncturedRelativeEquiv_inclusion (b : BranchTerms (modulusIdeal I)) :
    Sheaf.H.map (kernel.ι (reduce (F) (I.comap (j)))) 1
        (puncturedRelativeEquiv hdim I hi (QuotientAddGroup.mk b)) =
      puncturedSurfaceClass hdim (includeBranches (modulusIdeal I) b) := by
  obtain ⟨c, rfl⟩ := (puncturedInteriorEquiv hdim I).surjective b
  rw [← puncturedInteriorEquiv_inclusion, puncturedRelativeEquiv, AddEquiv.trans_apply,
    ← puncturedBranchQuotientEquiv_mk, AddEquiv.symm_apply_apply,
    relativeInteriorCohomologyEquiv_inclusion, puncturedSurfaceClass_apply,
    AddEquiv.symm_apply_apply, curveMilnorCohomologyEquiv_symm_mk]

end Puncture

variable [HenselianLocalRing R] (hi : genericPoint (Spec (.of R)) ∉ I.support)
    (hj : genericPoint (Spec (.of R)) ∉ J.support)

theorem surfaceBranchClass_relax (i : I ≤ J) (b : BranchTerms (modulusIdeal I)) :
    pointMap (relax (F) i) (z).val 2 (surfaceBranchClass hdim I hi b) =
      surfaceBranchClass hdim J hj (relaxBranches (modulusIdeal_mono i) b) := by
  let := punctured_regular_integral hdim
  apply (henselianRelativePunctureEquiv (z) (punctured_singleton_local R).symm
    (Iso.refl _) (F) J 0).injective
  rw [henselianRelativePunctureEquiv_relax, surfaceBranchClass_punctured,
    surfaceBranchClass_punctured]
  exact puncturedRelativeEquiv_relax hdim (punctured_generic_notMem hi)
    (punctured_generic_notMem hj) i b

theorem surfaceBranchClass_inclusion (b : BranchTerms (modulusIdeal I)) :
    pointMap (kernel.ι (reduce (F) I)) (z).val 2 (surfaceBranchClass hdim I hi b) =
      surfacePointClass hdim (includeBranches (modulusIdeal I) b) := by
  let := punctured_regular_integral hdim
  let e := henselianAbsolutePunctureEquiv (z) (punctured_singleton_local R).symm
    (Iso.refl _) (F) 0
  apply e.injective
  exact (henselianRelativePunctureEquiv_inclusion (z) (punctured_singleton_local R).symm
    (Iso.refl _) (F) (surfaceBranchClass hdim I hi b)).trans
      ((congrArg (Sheaf.H.map (kernel.ι (reduce (F) (I.comap (j)))) 1)
        (surfaceBranchClass_punctured hdim I hi b)).trans
          ((puncturedRelativeEquiv_inclusion hdim (punctured_generic_notMem hi) b).trans
            (e.apply_symm_apply _).symm))

theorem surfaceBranchClass_cycle (b : BranchTerms (modulusIdeal I)) :
    surfacePointCohomologyEquiv hdim
      (pointMap (kernel.ι (reduce (F) I)) (z).val 2 (surfaceBranchClass hdim I hi b)) =
        cycle hdim (includeBranches (modulusIdeal I) b) := by
  rw [surfaceBranchClass_inclusion, surfacePointCohomologyEquiv_class]

theorem surfaceBranchClass_order (p : InteriorPrime (modulusIdeal I))
    (a : Additive (Kappa p.val)ˣ) :
    surfacePointCohomologyEquiv hdim
      (pointMap (kernel.ι (reduce (F) I)) (z).val 2
        (surfaceBranchClass hdim I hi (putBranch (modulusIdeal I) p a))) =
          branchOrder hdim p.val a := by
  rw [surfaceBranchClass_cycle, includeBranches_putBranch, cycle_single]

end AlgebraicGeometry.Scheme.Nisnevich
