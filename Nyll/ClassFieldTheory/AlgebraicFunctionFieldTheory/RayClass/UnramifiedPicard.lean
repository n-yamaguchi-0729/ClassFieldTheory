/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.Degree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.ClassGroup.IntegralUnits

/-! # The ray class group of modulus zero and divisor classes -/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [HasPrincipalDivisors k K]

/-- The full ray group of modulus zero is the full Picard group, including degrees. -/
def unramifiedEquivPic : RayClassGroup (0 : Modulus k K) ≃* Multiplicative (Pic k K) :=
  (QuotientGroup.quotientMulEquivOfEq
    (show rayClassSubgroup (0 : Modulus k K) = IdeleClassGroup.integralSubgroup by
      rw [rayClassSubgroup, congruenceSubgroup_zero]
      rfl)).trans IdeleClassGroup.quotientIntegralSubgroupEquivPic

/-- On an idele class this is the ordinary divisor class. -/
theorem unramifiedEquivPic_mk (c : IdeleClassGroup k K) :
    unramifiedEquivPic (QuotientGroup.mk' (rayClassSubgroup (0 : Modulus k K)) c) =
      IdeleClassGroup.divisorClass c := rfl

/-- A divisor gives an unramified ray class without a choice of local parameters. -/
def ofDivisor : Multiplicative (Divisor k K) →* RayClassGroup (0 : Modulus k K) :=
  unramifiedEquivPic.symm.toMonoidHom.comp
    (QuotientAddGroup.mk' Divisor.principal).toMultiplicative

/-- An idele represents the ray class associated to its divisor. -/
theorem ofDivisor_idele (a : IdeleGroup k K) :
    ofDivisor (IdeleGroup.divisor a) =
      QuotientGroup.mk' (rayClassSubgroup (0 : Modulus k K)) (IdeleClassGroup.mk a) := by
  apply unramifiedEquivPic.injective
  rw [unramifiedEquivPic_mk, IdeleClassGroup.divisorClass_mk, ofDivisor,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  rfl

/-- Every unramified ray class comes from a divisor. -/
theorem ofDivisor_surjective :
    Function.Surjective (ofDivisor (k := k) (K := K)) := by
  intro x
  obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective (rayClassSubgroup (0 : Modulus k K)) x
  obtain ⟨a, rfl⟩ := IdeleClassGroup.mk_surjective c
  exact ⟨IdeleGroup.divisor a, ofDivisor_idele a⟩

/-- Passing to unramified rays kills precisely the principal divisors. -/
theorem ofDivisor_eq_one_iff (D : Divisor k K) :
    ofDivisor (Multiplicative.ofAdd D) = 1 ↔ Divisor.IsPrincipal D := by
  let e := unramifiedEquivPic (k := k) (K := K)
  change e.symm (Multiplicative.ofAdd (QuotientAddGroup.mk D)) = 1 ↔ _
  rw [← map_one e.symm, e.symm.injective.eq_iff]
  exact QuotientAddGroup.eq_zero_iff _

/-- The ray degree is the original divisor degree over the given ground field. -/
theorem degree_ofDivisor (D : Divisor k K) :
    degree (0 : Modulus k K) (ofDivisor (Multiplicative.ofAdd D)) =
      Multiplicative.ofAdd (Divisor.degree D) := by
  obtain ⟨a, ha⟩ := IdeleGroup.divisor_surjective (k := k) (K := K) (Multiplicative.ofAdd D)
  have he : (IdeleGroup.divisor a).toAdd = D := congrArg Multiplicative.toAdd ha
  rw [← ha, ofDivisor_idele, degree_mk, IdeleClassGroup.degree_mk, ← he]
  rfl

end FunctionField.RayClass
