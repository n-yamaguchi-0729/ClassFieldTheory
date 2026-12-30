/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisorsTopology
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.Norm
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.IntrinsicNorm
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.OnePlaceNorm

/-! # Norms of divisors with modulus

For a finite extension the norm on divisors is computed one completed
place at a time. The upstairs modulus may be any divisor at least the
ramification-weighted pullback. The diagonal map then gives the norm
on classes. No separability assumption or rational parameter is needed.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K L : Type*} [Field k] [Finite k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.EssFiniteType k K]
    (hd : Algebra.trdeg k K = 1) {m : Modulus k K} {n : Modulus k L}
    (h : pullbackDivisor L m ≤ n)

include hd h in
theorem norm_mem_congruence_of_pullback_le (a : IdeleGroup k L)
    (ha : a ∈ congruenceSubgroup n) : IdeleGroup.norm (K := K) a ∈ congruenceSubgroup m := by
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one hd
  exact norm_mem_congruenceSubgroup m _ (congruenceSubgroup_antitone h ha)

/-- The pushforward on divisors, before principal relations. -/
def modulusDivisorNorm (hd : Algebra.trdeg k K = 1) (h : pullbackDivisor L m ≤ n) :
    modulusDivisors n →* modulusDivisors m :=
  let f := QuotientGroup.map (congruenceSubgroup n) (congruenceSubgroup m)
    (IdeleGroup.norm (K := K) (L := L)) (fun a => norm_mem_congruence_of_pullback_le hd h a)
  (modulusDivisorsOfIdeles m).toMonoidHom.comp
    (f.comp (modulusDivisorsOfIdeles n).symm.toMonoidHom)

@[simp]
theorem modulusDivisorNorm_idele (a : IdeleGroup k L) :
    modulusDivisorNorm hd h (modulusDivisor n a) =
      modulusDivisor m (IdeleGroup.norm (K := K) a) := by
  change modulusDivisorNorm hd h (modulusDivisorsOfIdeles n (QuotientGroup.mk a)) = _
  rw [modulusDivisorNorm, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  rfl

/-- A single place contributes the norm in the extension of completions. -/
theorem modulusDivisorNorm_localSymbol (w : Place k L) (x : w.adicCompletionˣ) :
    modulusDivisorNorm hd h (modulusPoint n w (localSymbol n w x)) =
      modulusPoint m (w.restrict K)
        (localSymbol m (w.restrict K) (IdeleGroup.localNorm (K := K) w x)) := by
  rw [← modulusDivisor_placeIdele, modulusDivisorNorm_idele, IdeleGroup.norm_placeIdele,
    modulusDivisor_placeIdele]

/-- The local norm in rational quotient coordinates. -/
def modulusLocalNorm (hd : Algebra.trdeg k K = 1) (h : pullbackDivisor L m ≤ n)
    (w : Place k L) : (Lˣ ⧸ congruenceAt n w) →* (Kˣ ⧸ congruenceAt m (w.restrict K)) :=
  (modulusAt m (w.restrict K)).comp ((modulusDivisorNorm hd h).comp (modulusPoint n w))

@[simp]
theorem modulusLocalNorm_localSymbol (w : Place k L) (x : w.adicCompletionˣ) :
    modulusLocalNorm hd h w (localSymbol n w x) =
      localSymbol m (w.restrict K) (IdeleGroup.localNorm (K := K) w x) := by
  rw [modulusLocalNorm, MonoidHom.comp_apply, MonoidHom.comp_apply,
    modulusDivisorNorm_localSymbol, modulusAt_point]

@[simp]
theorem modulusDivisorNorm_point (w : Place k L) (x : Lˣ ⧸ congruenceAt n w) :
    modulusDivisorNorm hd h (modulusPoint n w x) =
      modulusPoint m (w.restrict K) (modulusLocalNorm hd h w x) := by
  obtain ⟨y, rfl⟩ := localSymbol_surjective n w x
  rw [modulusLocalNorm_localSymbol, modulusDivisorNorm_localSymbol]

/-- Reduction to any pair of smaller compatible moduli commutes with pushforward. -/
theorem mapModulusDivisors_norm {m' : Modulus k K} {n' : Modulus k L}
    (h' : pullbackDivisor L m' ≤ n') (hm : m' ≤ m) (hn : n' ≤ n) (a : modulusDivisors n) :
    mapModulusDivisors hm (modulusDivisorNorm hd h a) =
      modulusDivisorNorm hd h' (mapModulusDivisors hn a) := by
  obtain ⟨x, rfl⟩ := modulusDivisor_surjective n a
  rw [modulusDivisorNorm_idele, mapModulusDivisors_divisor, mapModulusDivisors_divisor,
    modulusDivisorNorm_idele]

variable [HasPrincipalDivisors k K] [HasPrincipalDivisors k L]

@[simp]
theorem modulusDivisorNorm_diag (x : Lˣ) :
    modulusDivisorNorm hd h (diag n x) = diag m (Units.map (Algebra.norm K) x) := by
  rw [← modulusDivisor_principal, modulusDivisorNorm_idele,
    IdeleGroup.norm_principalIdele_of_trdeg_eq_one hd, modulusDivisor_principal]

/-- The pushforward descends through the ordinary field norm on global functions. -/
def modulusNorm (hd : Algebra.trdeg k K = 1) (h : pullbackDivisor L m ≤ n) :
    ModulusClasses n →ₜ* ModulusClasses m where
  toMonoidHom := QuotientGroup.map _ _ (modulusDivisorNorm hd h) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (modulusDivisorNorm_diag hd h x).symm⟩)
  continuous_toFun := continuous_of_discreteTopology

@[simp]
theorem modulusNorm_mk (a : modulusDivisors n) :
    modulusNorm hd h (QuotientGroup.mk a) = QuotientGroup.mk (modulusDivisorNorm hd h a) := rfl

@[simp]
theorem modulusNorm_idele (a : IdeleGroup k L) :
    modulusNorm hd h (toModulusClasses n a) =
      toModulusClasses m (IdeleGroup.norm (K := K) a) :=
  congrArg (QuotientGroup.mk' _) (modulusDivisorNorm_idele hd h a)

theorem modulusDegree_norm (a : ModulusClasses n) :
    modulusDegree m (modulusNorm hd h a) = modulusDegree n a := by
  obtain ⟨x, rfl⟩ := toModulusClasses_surjective n a
  rw [modulusNorm_idele, modulusDegree_idele, modulusDegree_idele,
    IdeleGroup.degree_norm_of_trdeg_eq_one hd]

theorem mapModulusClasses_norm {m' : Modulus k K} {n' : Modulus k L}
    (h' : pullbackDivisor L m' ≤ n') (hm : m' ≤ m) (hn : n' ≤ n) (a : ModulusClasses n) :
    mapModulusClasses hm (modulusNorm hd h a) =
      modulusNorm hd h' (mapModulusClasses hn a) := by
  obtain ⟨x, rfl⟩ := toModulusClasses_surjective n a
  rw [modulusNorm_idele, mapModulusClasses_idele, mapModulusClasses_idele, modulusNorm_idele]

/-- With any rational presentation this recovers the classical ray norm
after reduction to the pullback level. -/
theorem modulusRayEquiv_modulusNorm [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] (a : ModulusClasses n) :
    modulusRayEquiv m (modulusNorm hd h a) =
      rayNorm (L := L) m (rayClassTransition h (modulusRayEquiv n a)) := by
  obtain ⟨x, rfl⟩ := toModulusClasses_surjective n a
  rw [modulusNorm_idele]
  change modulusRayEquiv m (QuotientGroup.mk (modulusDivisor m (IdeleGroup.norm (K := K) x))) =
    rayNorm m (rayClassTransition h (modulusRayEquiv n (QuotientGroup.mk (modulusDivisor n x))))
  rw [modulusRayEquiv_mk, modulusRayEquiv_mk, rayClassTransition_mk]
  exact (rayNorm_mk_idele m x).symm

end FunctionField.RayClass
