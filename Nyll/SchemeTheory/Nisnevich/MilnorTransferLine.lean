/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferFactor
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferInfinity

/-!
# Residues of rational functions on the projective line

We use the local ring of each monic irreducible polynomial on the
affine chart. At infinity we transport the origin through inversion.
Both residues are normalized with the uniformizer in the first slot.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open IsLocalRing Stacks.Chow Stacks.Chow.MonicIrreducibleOfDegree

attribute [local instance] Ideal.Quotient.field
  isDiscreteValuationRing_localizationAtPrime_polynomial

variable {F : Type u} [Field F] {d n : ℕ} (p : MonicIrreducibleOfDegree F d)

local notation "A" => Ideal.span ({poly p} : Set (Polynomial F))
local notation "D" => Localization.AtPrime (A)
local notation "Q" => (Polynomial F ⧸ (A))
local notation "R" => RatFunc F

theorem quotient_finite : FiniteDimensional F Q := (monic p).finite_quotient

/-- The residue at the closed point cut out by a monic irreducible polynomial. -/
def affineResidue (n : ℕ) : K R (n + 1) →+ K Q n :=
  (map (quotientRingEquivResidueField A).symm.toRingHom n).comp (tameResidue D R n)

/-- The residue at infinity in the coordinate reciprocal to `X`. -/
def infinityResidue (F : Type u) [Field F] (n : ℕ) : K (RatFunc F) (n + 1) →+ K F n :=
  (map (residueFieldAtOriginEquiv F).symm.toRingHom n).comp
    ((tameResidue (localRingAtOrigin F) (RatFunc F) n).comp
      (map (projectiveLineChartInversion F).toRingHom (n + 1)))

theorem monicIrreducibleResidue_toMilnorRing (x : K R (n + 1)) :
    monicIrreducibleResidue p (toMilnorRing R (n + 1) x) =
      (-1 : ℤ) ^ n • toMilnorRing Q n (affineResidue p n x) := by
  rw [monicIrreducibleResidue_eq_graded, gradedResidue_toMilnorRing, map_zsmul,
    affineResidue, AddMonoidHom.comp_apply, toMilnorRing_map]

theorem infinityResidueRing_toMilnorRing (x : K R (n + 1)) :
    infinityResidueRing F (toMilnorRing R (n + 1) x) =
      (-1 : ℤ) ^ n • toMilnorRing F n (infinityResidue F n x) := by
  rw [infinityResidueRing_eq_graded, ← toMilnorRing_map, gradedResidue_toMilnorRing,
    map_zsmul, infinityResidue, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, toMilnorRing_map]

theorem affineResidue_eq_zero_iff (x : K R (n + 1)) :
    affineResidue p n x = 0 ↔ monicIrreducibleResidue p (toMilnorRing R (n + 1) x) = 0 := by
  rw [monicIrreducibleResidue_toMilnorRing]
  constructor
  · intro h
    rw [h, map_zero, smul_zero]
  · intro h
    have he := congrArg ((-1 : ℤ) ^ n • ·) h
    rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, smul_zero] at he
    apply toMilnorRing_injective
    rw [he, map_zero]

theorem sigma_poly_injective :
    Function.Injective (fun q : Σ k, MonicIrreducibleOfDegree F k => poly q.2) := by
  rintro ⟨m, a⟩ ⟨l, b⟩ h
  change poly a = poly b at h
  obtain rfl : m = l := by rw [← natDegree_eq a, h, natDegree_eq b]
  exact congrArg (Sigma.mk m) (poly_injective h)

theorem finite_affineResidue (x : K R (n + 1)) :
    {q : Σ k, MonicIrreducibleOfDegree F k | affineResidue q.2 n x ≠ 0}.Finite := by
  obtain ⟨s, hs⟩ := exists_finset_forall_monicIrreducibleResidue_eq_zero
    (toMilnorRing R (n + 1) x)
  refine (s.finite_toSet.preimage (sigma_poly_injective (F := F)).injOn).subset ?_
  intro q h
  exact by_contra fun he => h ((affineResidue_eq_zero_iff _ _).mpr (hs _ _ he))

end AlgebraicGeometry.RingMilnor.BassTate
