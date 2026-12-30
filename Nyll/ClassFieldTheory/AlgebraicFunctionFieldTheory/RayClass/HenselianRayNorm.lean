/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianRay
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianNormMap
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.Norm

/-! # Norm and reduction at a ramification-weighted ray modulus -/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L]
    {I J : Type*} (v : I → Place k K) (w : J → Place k L)
    (h : ∀ j, (w j).restrict K ∈ Set.range v)

variable (m : Modulus k K) (hm : ∀ i, m (v i) = 0)

include h hm in
theorem pullbackDivisor_zero_at_interior (j : J) : pullbackDivisor L m (w j) = 0 := by
  obtain ⟨i, hi⟩ := h j
  rw [pullbackDivisor_apply, ← hi, hm, mul_zero]

variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] [Algebra.EssFiniteType k K] [HasPrincipalDivisors k K]
    [HasPrincipalDivisors k L] (hd : Algebra.trdeg k K = 1)

local notation "n₀" => pullbackDivisor L m
local notation "hn₀" => pullbackDivisor_zero_at_interior v w h m hm

/-- The classical norm on ray classes is computed by restricting the
completed norm to henselian classes and reducing there. -/
theorem rayNorm_henselianBoundaryReduction (a : henselianOpenCurveClasses w) :
    rayNorm (L := L) m (henselianBoundaryReduction w n₀ hn₀ a) =
      henselianBoundaryReduction v m hm (henselianNorm v w h hd a) := by
  obtain ⟨b, rfl⟩ := (isQuotientMap_henselianProjection w).surjective a
  exact rayNorm_mk_idele m b.val

/-- The same norm descends directly on the two henselian presentations. -/
def henselianRayNorm (hd : Algebra.trdeg k K = 1) :
    (henselianOpenCurveClasses w ⧸ (henselianBoundaryReduction w n₀ hn₀).ker) →*
      (henselianOpenCurveClasses v ⧸ (henselianBoundaryReduction v m hm).ker) := by
  refine QuotientGroup.map _ _ (henselianNorm v w h hd).toMonoidHom ?_
  intro a ha
  change henselianBoundaryReduction v m hm (henselianNorm v w h hd a) = 1
  rw [← rayNorm_henselianBoundaryReduction, MonoidHom.mem_ker.mp ha, map_one]

variable [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]

theorem henselianRayEquiv_norm
    (a : henselianOpenCurveClasses w ⧸ (henselianBoundaryReduction w n₀ hn₀).ker) :
    henselianRayEquiv v m hm (henselianRayNorm v w h m hm hd a) =
      rayNorm (L := L) m (henselianRayEquiv w n₀ hn₀ a) := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ a
  change henselianRayEquiv v m hm (QuotientGroup.mk (henselianNorm v w h hd b)) =
    rayNorm (L := L) m (henselianRayEquiv w n₀ hn₀ (QuotientGroup.mk b))
  rw [henselianRayEquiv_mk, henselianRayEquiv_mk, rayNorm_henselianBoundaryReduction]

theorem henselianRayEquiv_symm_norm (a : RayClassGroup n₀) :
    (henselianRayEquiv v m hm).symm (rayNorm (L := L) m a) =
      henselianRayNorm v w h m hm hd ((henselianRayEquiv w n₀ hn₀).symm a) := by
  apply (henselianRayEquiv v m hm).injective
  rw [ContinuousMulEquiv.apply_symm_apply, henselianRayEquiv_norm,
    ContinuousMulEquiv.apply_symm_apply]

end FunctionField.RayClass
