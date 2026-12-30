/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisorsNorm
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianRayNorm
import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # Reduction of open-curve classes to divisors with modulus -/

@[expose] public section

noncomputable section

open AlgebraicCurve Topology

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [HasPrincipalDivisors k K]
    {I : Type*} (v : I → Place k K) (m : Modulus k K) (hm : ∀ i, m (v i) = 0)

/-- Completed open-curve classes reduced to the local divisor presentation. -/
def modulusReduction (hm : ∀ i, m (v i) = 0) : OpenCurveClasses v →* ModulusClasses m :=
  (modulusRayEquiv m).symm.toMonoidHom.comp (boundaryReduction v m hm)

/-- Reduction using only henselian components along the boundary. -/
def henselianModulusReduction (hm : ∀ i, m (v i) = 0) :
    henselianOpenCurveClasses v →* ModulusClasses m :=
  (modulusReduction v m hm).comp (henselianOpenCurveClasses v).subtype

theorem modulusReduction_idele (a : IdeleGroup k K) :
    modulusReduction v m hm (openCurveIdele v a) = toModulusClasses m a :=
  modulusRayEquiv_symm_mk m a

theorem henselianModulusReduction_idele (a : henselianIdeles v) :
    henselianModulusReduction v m hm (henselianProjection v a) = toModulusClasses m a.val :=
  modulusReduction_idele v m hm a.val

@[simp]
theorem modulusRayEquiv_reduction (a : OpenCurveClasses v) :
    modulusRayEquiv m (modulusReduction v m hm a) = boundaryReduction v m hm a :=
  (modulusRayEquiv m).apply_symm_apply _

@[simp]
theorem modulusRayEquiv_henselianReduction (a : henselianOpenCurveClasses v) :
    modulusRayEquiv m (henselianModulusReduction v m hm a) = henselianBoundaryReduction v m hm a :=
  modulusRayEquiv_reduction v m hm a.val

theorem modulusReduction_ker : (modulusReduction v m hm).ker = boundaryUnits v m := by
  rw [modulusReduction, MonoidHom.ker_comp_of_injective _ _ (modulusRayEquiv m).symm.injective,
    boundaryReduction_ker]

theorem henselianModulusReduction_ker : (henselianModulusReduction v m hm).ker =
    (boundaryUnits v m).comap (henselianOpenCurveClasses v).subtype := by
  rw [henselianModulusReduction, ← MonoidHom.comap_ker, modulusReduction_ker]

theorem modulusReduction_surjective : Function.Surjective (modulusReduction v m hm) :=
  (modulusRayEquiv m).symm.surjective.comp (boundaryReduction_surjective v m hm)

theorem mapModulusClasses_reduction {n : Modulus k K} (hn : ∀ i, n (v i) = 0) (h : n ≤ m)
    (a : OpenCurveClasses v) :
    mapModulusClasses h (modulusReduction v m hm a) = modulusReduction v n hn a := by
  obtain ⟨x, rfl⟩ := surjective_openCurveIdele v a
  rw [modulusReduction_idele, mapModulusClasses_idele, modulusReduction_idele]

theorem mapModulusClasses_henselianReduction {n : Modulus k K} (hn : ∀ i, n (v i) = 0)
    (h : n ≤ m) (a : henselianOpenCurveClasses v) :
    mapModulusClasses h (henselianModulusReduction v m hm a) = henselianModulusReduction v n hn a :=
  mapModulusClasses_reduction v m hm hn h a.val

variable [Finite k]

section Topology

variable [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

theorem isQuotientMap_modulusReduction : IsQuotientMap (modulusReduction v m hm) := by
  refine (show IsOpenMap (modulusReduction v m hm) from fun _ _ => isOpen_discrete _).isQuotientMap
    ?_ (modulusReduction_surjective v m hm)
  apply ProCGroups.MonoidHom.continuous_of_isOpen_ker_to_discrete
  rw [modulusReduction_ker]
  exact isOpen_boundaryUnits v m

theorem isQuotientMap_henselianModulusReduction :
    IsQuotientMap (henselianModulusReduction v m hm) :=
  (modulusRayContinuousEquiv m).symm.toHomeomorph.isQuotientMap.comp
    (isQuotientMap_henselianBoundaryReduction v m hm)

end Topology

variable {L : Type*} [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.EssFiniteType k K] [HasPrincipalDivisors k L]
    {J : Type*} (w : J → Place k L) (hw : ∀ j, (w j).restrict K ∈ Set.range v)
    (hd : Algebra.trdeg k K = 1) (n : Modulus k L) (hn : ∀ j, n (w j) = 0)
    (h : pullbackDivisor L m ≤ n)

theorem modulusNorm_reduction (a : OpenCurveClasses w) :
    modulusNorm hd h (modulusReduction w n hn a) =
      modulusReduction v m hm (openCurveNorm v w hw hd a) := by
  obtain ⟨x, rfl⟩ := surjective_openCurveIdele w a
  rw [modulusReduction_idele, modulusNorm_idele, openCurveNorm_idele, modulusReduction_idele]

theorem modulusNorm_henselianReduction (a : henselianOpenCurveClasses w) :
    modulusNorm hd h (henselianModulusReduction w n hn a) =
      henselianModulusReduction v m hm (henselianNorm v w hw hd a) :=
  modulusNorm_reduction v m hm w hw hd n hn h a.val

end FunctionField.RayClass
