/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisorsTransition
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.UnramifiedPicard

/-! # Ordinary divisors, Picard groups and degree

At modulus zero the local divisor presentation reduces to the usual
divisor group and its Picard quotient. Thus at every modulus we can
forget the unit data and compute degree on ordinary divisors.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- With no congruence data the local classes are ordinary divisors. -/
def modulusDivisorsZeroEquiv :
    modulusDivisors (0 : Modulus k K) ≃* Multiplicative (Divisor k K) := by
  refine (modulusDivisorsOfIdeles (0 : Modulus k K)).symm.trans
    (QuotientGroup.liftEquiv _ IdeleGroup.divisor_surjective ?_)
  rw [congruenceSubgroup_zero]
  exact SetLike.ext fun a => (IdeleGroup.divisor_eq_one_iff a).symm

@[simp]
theorem modulusDivisorsZeroEquiv_divisor (a : IdeleGroup k K) :
    modulusDivisorsZeroEquiv (modulusDivisor (0 : Modulus k K) a) = IdeleGroup.divisor a := by
  change modulusDivisorsZeroEquiv (modulusDivisorsOfIdeles 0 (QuotientGroup.mk a)) = _
  unfold modulusDivisorsZeroEquiv
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

variable (m : Modulus k K)

/-- Forget the local units retained by the modulus. -/
def underlyingDivisor : modulusDivisors m →* Multiplicative (Divisor k K) :=
  modulusDivisorsZeroEquiv.toMonoidHom.comp (mapModulusDivisors (show 0 ≤ m from bot_le))

@[simp]
theorem underlyingDivisor_divisor (a : IdeleGroup k K) :
    underlyingDivisor m (modulusDivisor m a) = IdeleGroup.divisor a := by
  rw [underlyingDivisor, MonoidHom.comp_apply, mapModulusDivisors_divisor,
    MulEquiv.coe_toMonoidHom, modulusDivisorsZeroEquiv_divisor]

@[simp]
theorem underlyingDivisor_point (v : Place k K) (x : Kˣ) :
    underlyingDivisor m (modulusPoint m v (QuotientGroup.mk x)) =
      Multiplicative.ofAdd (Finsupp.single v (v.ord (x : K))) := by
  rw [← localSymbol_principal m v, ← modulusDivisor_placeIdele, underlyingDivisor_divisor,
    IdeleGroup.divisor_placeIdele, IdeleGroup.localOrder_algebraMap]

theorem underlyingDivisor_surjective : Function.Surjective (underlyingDivisor m) := by
  intro D
  obtain ⟨a, rfl⟩ := IdeleGroup.divisor_surjective D
  exact ⟨_, underlyingDivisor_divisor m a⟩

theorem underlyingDivisor_map {n : Modulus k K} (h : n ≤ m) (a : modulusDivisors m) :
    underlyingDivisor n (mapModulusDivisors h a) = underlyingDivisor m a := by
  obtain ⟨x, rfl⟩ := modulusDivisor_surjective m a
  rw [mapModulusDivisors_divisor, underlyingDivisor_divisor, underlyingDivisor_divisor]

variable [HasPrincipalDivisors k K]

theorem underlyingDivisor_diag (x : Kˣ) (v : Place k K) :
    (underlyingDivisor m (diag m x)).toAdd v = v.ord (x : K) := by
  rw [← modulusDivisor_principal, underlyingDivisor_divisor,
    IdeleGroup.divisor_principalIdele_apply]

/-- At modulus zero we recover the ordinary Picard group in all degrees. -/
def modulusClassesZeroEquiv :
    ModulusClasses (0 : Modulus k K) ≃* Multiplicative (Pic k K) :=
  (modulusRayEquiv 0).trans unramifiedEquivPic

theorem modulusClassesZeroEquiv_map (a : modulusDivisors m) :
    modulusClassesZeroEquiv
      (mapModulusClasses (show 0 ≤ m from bot_le) (QuotientGroup.mk a)) =
        Multiplicative.ofAdd (QuotientAddGroup.mk (underlyingDivisor m a).toAdd) := by
  obtain ⟨x, rfl⟩ := modulusDivisor_surjective m a
  rw [mapModulusClasses_mk, mapModulusDivisors_divisor, underlyingDivisor_divisor,
    modulusClassesZeroEquiv, MulEquiv.trans_apply, modulusRayEquiv_mk]
  rfl

/-- The degree of a divisor class with modulus, measured over `k`. -/
def modulusDegree : ModulusClasses m →* Multiplicative ℤ :=
  (degree m).comp (modulusRayEquiv m).toMonoidHom

@[simp]
theorem modulusDegree_idele (a : IdeleGroup k K) :
    modulusDegree m (toModulusClasses m a) = IdeleGroup.degree a := by
  change degree m (modulusRayEquiv m (QuotientGroup.mk (modulusDivisor m a))) = _
  rw [modulusRayEquiv_mk]
  rfl

/-- The degree depends only on the underlying ordinary divisor. -/
theorem modulusDegree_mk (a : modulusDivisors m) :
    (modulusDegree m (QuotientGroup.mk a)).toAdd =
      Divisor.degree (underlyingDivisor m a).toAdd := by
  obtain ⟨x, rfl⟩ := modulusDivisor_surjective m a
  rw [underlyingDivisor_divisor, ← IdeleGroup.degree_apply, ← modulusDegree_idele m]
  rfl

theorem modulusDegree_point (v : Place k K) (x : Kˣ) :
    (modulusDegree m (QuotientGroup.mk (modulusPoint m v (QuotientGroup.mk x)))).toAdd =
      v.ord (x : K) * v.deg := by
  rw [modulusDegree_mk, underlyingDivisor_point]
  exact Divisor.degree_single v _

theorem modulusDegree_map {n : Modulus k K} (h : n ≤ m) (a : ModulusClasses m) :
    modulusDegree n (mapModulusClasses h a) = modulusDegree m a := by
  obtain ⟨x, rfl⟩ := toModulusClasses_surjective m a
  rw [mapModulusClasses_idele, modulusDegree_idele, modulusDegree_idele]

/-- The divisor comparison restricts to the degree-zero parts. -/
def modulusDegreeZeroEquiv : (modulusDegree m).ker ≃* (degree m).ker :=
  (modulusRayEquiv m).subgroupMap (modulusDegree m).ker |>.trans
    (MulEquiv.subgroupCongr (by
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact hx
      · intro y hy
        obtain ⟨x, rfl⟩ := (modulusRayEquiv m).surjective y
        exact ⟨x, hy, rfl⟩))

@[simp]
theorem modulusDegreeZeroEquiv_apply (x : (modulusDegree m).ker) :
    (modulusDegreeZeroEquiv m x).val = modulusRayEquiv m x.val := rfl

end FunctionField.RayClass
