/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBranchComparison
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceTransition

/-! # Extension of families of branch functions under a weaker modulus -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry.Scheme TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport Stacks.LocalCohomology

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R]

section Families

variable {I J : Ideal R} (i : I ≤ J)

/-- The same prime divisor is also interior for the weaker modulus. -/
abbrev relaxPrime (p : InteriorPrime I) : InteriorPrime J :=
  ⟨p.val, fun hp => p.property (i.trans hp)⟩

/-- Extend the functions by one on the newly admitted branches. -/
def relaxBranches : BranchTerms I →+ BranchTerms J :=
  extendSum (fun p : HeightOnePrime R => Additive (Kappa p)ˣ)
    (fun _ hx h => hx (i.trans h))

/-- Forget the modulus by extending by one on all omitted branches. -/
def includeBranches (I : Ideal R) : BranchTerms I →+ Residues R :=
  extendAll (fun p : HeightOnePrime R => Additive (Kappa p)ˣ)
    (fun p => ¬ I ≤ p.val.asIdeal)

theorem includeBranches_apply (b : BranchTerms I) (p : HeightOnePrime R)
    (hp : ¬ I ≤ p.val.asIdeal) : includeBranches I b p = b ⟨p, hp⟩ :=
  extendAll_apply (fun q : HeightOnePrime R => Additive (Kappa q)ˣ)
    (fun q => ¬ I ≤ q.val.asIdeal) b p hp

theorem includeBranches_apply_zero (b : BranchTerms I) (p : HeightOnePrime R)
    (hp : I ≤ p.val.asIdeal) : includeBranches I b p = 0 :=
  extendAll_apply_zero (fun q : HeightOnePrime R => Additive (Kappa q)ˣ)
    (fun q => ¬ I ≤ q.val.asIdeal) b p (not_not.mpr hp)

theorem includeBranches_injective (I : Ideal R) : Function.Injective (includeBranches I) :=
  extendAll_injective _ _

theorem includeBranches_relax (b : BranchTerms I) :
    includeBranches J (relaxBranches i b) = includeBranches I b :=
  extendAll_extendSum _ _ _ _

@[simp]
theorem restrictResidues_includeBranches (b : BranchTerms I) :
    restrictResidues I (includeBranches I b) = b := by
  apply DFinsupp.ext
  intro p
  exact includeBranches_apply b p.val p.property

@[simp]
theorem includeBranches_putBranch (p : InteriorPrime I) (z : Additive (Kappa p.val)ˣ) :
    includeBranches I (putBranch I p z) = single p.val z := by
  apply DFinsupp.ext
  intro q
  by_cases h : I ≤ q.val.asIdeal
  · rw [includeBranches_apply_zero _ q h]
    exact (single_apply_ne (show p.val ≠ q from fun he => p.property (he.symm ▸ h)) z).symm
  · rw [includeBranches_apply _ q h]
    rfl

@[simp]
theorem relaxBranches_putBranch (p : InteriorPrime I) (z : Additive (Kappa p.val)ˣ) :
    relaxBranches i (putBranch I p z) = putBranch J (relaxPrime i p) z := by
  apply includeBranches_injective J
  rw [includeBranches_relax, includeBranches_putBranch]
  exact (includeBranches_putBranch (relaxPrime i p) z).symm

end Families

theorem modulusIdeal_mono {I J : (Spec (.of R)).IdealSheafData} (i : I ≤ J) :
    modulusIdeal I ≤ modulusIdeal J :=
  (specIdealSheafOrderIso R).symm.monotone i

attribute [local instance] IsRegularLocalRing.isDomain

variable [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)
    {I J : (Spec (.of R)).IdealSheafData} (i : I ≤ J)

local notation "j" => puncturedSpectrumInclusion R

theorem puncturedInteriorEquiv_inclusion (b : InteriorTerms (I.comap (j)) 1) :
    puncturedDivisorEquiv hdim (includeInterior 1 (I.comap (j)) b) =
      includeBranches (modulusIdeal I) (puncturedInteriorEquiv hdim I b) := by
  apply DFinsupp.ext
  intro p
  obtain ⟨x, rfl⟩ := (puncturedPointEquiv hdim).surjective p
  rw [puncturedDivisorEquiv_apply]
  by_cases hx : x.val ∈ (I.comap (j)).support
  · rw [includeInterior_apply_zero _ b x hx, map_zero,
      includeBranches_apply_zero _ _ ((punctured_mem_support_iff hdim I x).mp hx)]
  · rw [includeInterior_apply _ b x hx,
      includeBranches_apply _ _ ((punctured_mem_support_iff hdim I x).not.mp hx)]
    exact (puncturedInteriorEquiv_apply hdim I ⟨x, hx⟩ b).symm

theorem puncturedInteriorEquiv_relax (b : InteriorTerms (I.comap (j)) 1) :
    puncturedInteriorEquiv hdim J (relaxInterior (IdealSheafData.comap_mono (j) i) 1 b) =
      relaxBranches (modulusIdeal_mono i) (puncturedInteriorEquiv hdim I b) := by
  apply includeBranches_injective (modulusIdeal J)
  rw [includeBranches_relax, ← puncturedInteriorEquiv_inclusion,
    ← puncturedInteriorEquiv_inclusion, includeInterior_relax]

end AlgebraicGeometry.RingMilnor.Surface
