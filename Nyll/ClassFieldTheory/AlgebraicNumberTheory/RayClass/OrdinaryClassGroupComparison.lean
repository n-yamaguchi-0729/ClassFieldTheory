/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.OrdinaryRayClassModulus
public import Nyll.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassOfFinitePrime
public import Nyll.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayPrincipalIdealSubgroup
public import Mathlib.RingTheory.ClassGroup.Basic

/-!
# The ordinary ray class group and the ideal class group

The ray modulus with zero finite part and no real conditions gives precisely
the ordinary ideal class group.  The equivalence below also identifies their
finite-prime classes.
-/

@[expose] public section

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

variable {K : Type*} [Field K] [NumberField K]

/-- Every fractional ideal is prime to the ordinary ray modulus. -/
theorem ordinary_rayClassPrimeToIdeals_eq_top :
    rayClassPrimeToIdeals (ordinaryRayClassModulus K) = ⊤ := by
  ext I
  constructor
  · exact fun _ => Subgroup.mem_top _
  · intro _
    change I ∈ ClassFieldTheory.FractionalIdealFactorization.primeTo (F := K)
      (↑(ordinaryRayClassModulus K).finitePart.support)
    intro v hv
    change v ∈ (0 : HeightOneSpectrum (𝓞 K) →₀ ℕ).support at hv
    simp only [Finsupp.support_zero, Finset.notMem_empty] at hv

private theorem ordinary_rayPrincipalIdealSubgroup_eq_range :
    rayPrincipalIdealSubgroup (ordinaryRayClassModulus K) =
      (toPrincipalIdeal (𝓞 K) K).range := by
  have hSet :
      {I : NumberFieldFractionalIdealGroup K |
        ∃ x : Kˣ,
          IsRayCongruent (ordinaryRayClassModulus K) x ∧
            toPrincipalIdeal (𝓞 K) K x = I} =
        ((toPrincipalIdeal (𝓞 K) K).range : Set _) := by
    ext I
    simp only [IsRayCongruent, ordinaryRayClassModulus, Finsupp.support_zero, Finset.notMem_empty,
      FunLike.coe_zero, Pi.zero_apply, IsEmpty.forall_iff, implies_true, and_self,
      toPrincipalIdeal_eq_iff, true_and, Set.mem_ofPred_eq, MonoidHom.coe_range, Set.mem_range]
  calc
    rayPrincipalIdealSubgroup (ordinaryRayClassModulus K) =
        Subgroup.closure ((toPrincipalIdeal (𝓞 K) K).range : Set _) := by
      rw [rayPrincipalIdealSubgroup, hSet]
    _ = _ := Subgroup.closure_eq _

/-- The ordinary ray modulus imposes no restriction on fractional ideals. -/
noncomputable def ordinaryRayIdealsEquiv :
    rayClassPrimeToIdeals (ordinaryRayClassModulus K) ≃*
      NumberFieldFractionalIdealGroup K :=
  (MulEquiv.subgroupCongr ordinary_rayClassPrimeToIdeals_eq_top).trans
    Subgroup.topEquiv

private theorem ordinaryRayIdealsEquiv_apply
    (I : rayClassPrimeToIdeals (ordinaryRayClassModulus K)) :
    ordinaryRayIdealsEquiv I = I.val := rfl

/-- The ordinary ray principal subgroup maps to the principal fractional ideals. -/
theorem ordinary_rayPrincipalIdealSubgroup_map :
    (rayPrincipalIdealSubgroupInPrimeTo
      (ordinaryRayClassModulus K)).map
        (ordinaryRayIdealsEquiv (K := K) : _ →* _) =
      (toPrincipalIdeal (𝓞 K) K).range := by
  ext I
  constructor
  · rintro ⟨J, hJ, rfl⟩
    change J.val ∈ rayPrincipalIdealSubgroup (ordinaryRayClassModulus K) at hJ
    rw [ordinary_rayPrincipalIdealSubgroup_eq_range (K := K)] at hJ
    change ordinaryRayIdealsEquiv J ∈ (toPrincipalIdeal (𝓞 K) K).range
    rw [ordinaryRayIdealsEquiv_apply]
    exact hJ
  · intro hI
    let J : rayClassPrimeToIdeals (ordinaryRayClassModulus K) :=
      ⟨I, by rw [ordinary_rayClassPrimeToIdeals_eq_top]; trivial⟩
    refine ⟨J, ?_, ?_⟩
    · change I ∈ rayPrincipalIdealSubgroup (ordinaryRayClassModulus K)
      rw [ordinary_rayPrincipalIdealSubgroup_eq_range (K := K)]
      exact hI
    · exact ordinaryRayIdealsEquiv_apply J

/-- The ideal-theoretic ray class group at the trivial modulus is the
ordinary ideal class group. -/
noncomputable def ordinaryRayClassGroupEquivClassGroup :
    RayClassGroup (ordinaryRayClassModulus K) ≃* ClassGroup (𝓞 K) :=
  (QuotientGroup.congr
      (rayPrincipalIdealSubgroupInPrimeTo (ordinaryRayClassModulus K))
      (toPrincipalIdeal (𝓞 K) K).range
      ordinaryRayIdealsEquiv
      ordinary_rayPrincipalIdealSubgroup_map).trans
    (ClassGroup.equiv K).symm

/-- The equivalence takes the ordinary ray class of a finite prime to the
usual prime ideal class. -/
theorem ordinaryRayClassGroupEquivClassGroup_prime
    (v : HeightOneSpectrum (𝓞 K)) :
    ordinaryRayClassGroupEquivClassGroup
        (ordinaryRayClassOfFinitePrime v) =
      ClassGroup.mk K (finitePrimeFractionalIdeal v) := by
  apply (ClassGroup.equiv K).injective
  simp only [ordinaryRayClassGroupEquivClassGroup, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply, ordinaryRayClassOfFinitePrime,
    rayClassOfFinitePrime, ClassGroup.equiv_mk]
  rw [QuotientGroup.congr_mk']
  simp only [ordinaryRayIdealsEquiv_apply]
  simp only [FractionalIdeal.canonicalEquiv_self, RingEquiv.coe_mulEquiv_refl]
  congr 1

end ClassFieldTheory
