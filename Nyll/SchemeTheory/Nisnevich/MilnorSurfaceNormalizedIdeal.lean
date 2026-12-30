/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceDepth
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNormalization

/-! # Induced modulus and conductor on a normalized branch -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

open Modification

variable {R : Type u} [CommRing R] (J : Ideal R) (p : HeightOnePrime R)

theorem normalization_faithful : FaithfulSMul (BranchRing p) (Normalization p) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b h => by
    apply IsFractionRing.injective (BranchRing p) (Kappa p)
    rw [IsScalarTower.algebraMap_apply (BranchRing p) (Normalization p) (Kappa p) a,
      IsScalarTower.algebraMap_apply (BranchRing p) (Normalization p) (Kappa p) b, h]

theorem normalization_localHom :
    IsLocalHom (algebraMap (BranchRing p) (Normalization p)) := by
  let := normalization_faithful p
  exact Algebra.IsIntegral.isLocalHom _ _

theorem branchConductor_ne_bot [IsNagataRing R] :
    conductorIdeal (BranchRing p) (Normalization p) ≠ ⊥ := by
  let := normalization_fraction p
  let := normalization_finite p
  exact conductorIdeal_ne_bot _ (Kappa p)

/-- Extension of the surface ideal to the normalization of the branch. -/
def normalizedIdeal : Ideal (Normalization p) :=
  (J.map (Ideal.Quotient.mk p.val.asIdeal)).map (algebraMap (BranchRing p) (Normalization p))

theorem normalizedIdeal_ne_bot (hp : ¬ J ≤ p.val.asIdeal) :
    normalizedIdeal J p ≠ ⊥ := by
  let := normalization_faithful p
  apply Ideal.map_ne_bot_of_ne_bot
  rwa [Ne, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

theorem normalizedIdeal_ne_top [HenselianLocalRing R] (hJ : J ≠ ⊤) :
    normalizedIdeal J p ≠ ⊤ := by
  let := branch_henselian p
  let := IsLocalHom.of_surjective (Ideal.Quotient.mk p.val.asIdeal) Ideal.Quotient.mk_surjective
  let := normalization_local p
  let := normalization_localHom p
  have h : normalizedIdeal J p ≤ maximalIdeal (Normalization p) :=
    (Ideal.map_mono ((Ideal.map_mono (le_maximalIdeal hJ)).trans
      (map_maximalIdeal_le (Ideal.Quotient.mk p.val.asIdeal)))).trans
      (map_maximalIdeal_le (algebraMap (BranchRing p) (Normalization p)))
  exact ne_top_of_le_ne_top (Ideal.IsPrime.ne_top inferInstance) h

theorem normalizedIdeal_pow (r : ℕ) : normalizedIdeal (J ^ r) p = normalizedIdeal J p ^ r := by
  rw [normalizedIdeal, normalizedIdeal, Ideal.map_pow, Ideal.map_pow]

/-- Multiplicity of the induced divisor at the unique point over the closed point. -/
def normalizedDepth : ℕ := idealDepth (normalizedIdeal J p)

/-- The loss of precision in descending from the normalization, independent of the modulus. -/
def conductorDepth : ℕ := idealDepth (conductorIdeal (BranchRing p) (Normalization p))

/-- Length of the quotient module on the normalized branch. -/
abbrev normalizedLength {S : Type u} [CommRing S] (I : Ideal S) : ℕ∞ :=
  Module.length S (S ⧸ I)

attribute [local instance] IsRegularLocalRing.isDomain

variable [IsRegularLocalRing R] [HenselianLocalRing R] [IsNagataRing R]
    (hdim : ringKrullDim R = 2)

include hdim

theorem normalizedDepth_eq_length (hp : ¬ J ≤ p.val.asIdeal) :
    (normalizedDepth J p : ℕ∞) = normalizedLength (normalizedIdeal J p) := by
  let := normalization_dvr p hdim
  exact idealDepth_eq_length (normalizedIdeal_ne_bot J p hp)

theorem conductorDepth_eq_length :
    (conductorDepth p : ℕ∞) =
      normalizedLength (conductorIdeal (BranchRing p) (Normalization p)) := by
  let := normalization_dvr p hdim
  exact idealDepth_eq_length (branchConductor_ne_bot p)

theorem normalizedDepth_pow (hp : ¬ J ≤ p.val.asIdeal) (r : ℕ) :
    normalizedDepth (J ^ r) p = normalizedDepth J p * r := by
  let := normalization_dvr p hdim
  rw [normalizedDepth, normalizedIdeal_pow, idealDepth_pow (normalizedIdeal_ne_bot J p hp)]
  rfl

theorem normalizedDepth_pos (hp : ¬ J ≤ p.val.asIdeal) (hJ : J ≠ ⊤) :
    0 < normalizedDepth J p := by
  let := normalization_dvr p hdim
  exact idealDepth_pos (normalizedIdeal_ne_bot J p hp) (normalizedIdeal_ne_top J p hJ)

end AlgebraicGeometry.RingMilnor.Surface
