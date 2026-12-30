/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
import Nyll.AlgebraicCurves.Places.CompletionQuotientFiniteness

/-! # Stalks on vertical curves and completed places

The smooth model may differ from the open curve supplying the original
function field. Use the actual generic map to the smooth model, so that the
two routes for evaluating a stalk element in the completion coincide. -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicCurve IsLocalRing
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open scoped AlgebraicCurve.Place

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

attribute [local instance] isDominant_fromSpecStalk_genericPoint
attribute [local instance] AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] {D T : Scheme.{u}} [IsIntegral D] [IsIntegral T]
    (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : T ⟶ D) [IsOpenImmersion j] (x : closedPoints D)

local notation "P" => openSourcePlaceEquiv d j x
local notation "S" => D.presheaf.stalk x.val
local notation "F" => T.functionField
local notation "p₀" => T.fromSpecStalk (genericPoint T) ≫ j

/-- The morphism from the smooth model's stalk to the original generic field. -/
def verticalStalkToField : S →+* F :=
  let _ := genericFieldSourceStalkAlgebra p₀ x.val
  algebraMap S F

/-- This local map induces the canonical generic point of the open curve. -/
theorem verticalStalkToField_fromSpecStalk :
    Spec.map (CommRingCat.ofHom (verticalStalkToField j x)) ≫ D.fromSpecStalk x.val = p₀ :=
  genericFieldSourceStalkMap_fromSpecStalk p₀ x.val

/-- The smooth-model stalk expressed in the original function field. -/
def verticalStalkEquiv :
    let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
    S ≃+* (P).toValuationSubring := by
  intro alg
  exact closedPointSourceStalkValuationEquiv d p₀
    ((Category.assoc _ _ _).trans (fromSpecStalk_genericPoint_comp_base (j ≫ d))) x

/-- The stalk map to the integer ring at the corresponding completed place. -/
def verticalStalkMap :
    let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
    S →+* (P).adicCompletionIntegers := by
  intro alg
  exact (algebraMap (P).toValuationSubring (P).adicCompletionIntegers).comp
    (verticalStalkEquiv d j x).toRingHom

/-- Evaluation in the completion through the integer ring agrees with
evaluation through the original generic point. -/
theorem verticalStalkMap_toField (a : S) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
    let _ : Algebra S F := genericFieldSourceStalkAlgebra p₀ x.val
    algebraMap (P).adicCompletionIntegers (P).adicCompletion (verticalStalkMap d j x a) =
      algebraMap F (P).adicCompletion (algebraMap S F a) := by
  intro alg inc
  rfl

/-- The completion square commutes as a square of ring homomorphisms. -/
theorem verticalStalkMap_comp :
    let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
    (algebraMap (P).adicCompletionIntegers (P).adicCompletion).comp (verticalStalkMap d j x) =
      (algebraMap F (P).adicCompletion).comp (verticalStalkToField j x) := by
  intro alg
  rfl

/-- The local intersection order is unchanged after completion. -/
theorem verticalStalkMap_mem_maximalIdeal_pow_iff (n : ℕ) (a : S) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
    verticalStalkMap d j x a ∈ maximalIdeal (P).adicCompletionIntegers ^ n ↔
      a ∈ maximalIdeal S ^ n := by
  intro alg
  let e := verticalStalkEquiv d j x
  refine (Place.CompletionQuotients.algebraMap_mem_completionIdeal_pow_iff (P) n (e a)).trans ?_
  rw [← map_ringEquiv_maximalIdeal e, ← Ideal.map_pow]
  exact (Ideal.mem_comap).symm.trans
    (iff_of_eq (congrArg (a ∈ ·) (Ideal.comap_map_of_bijective e.toRingHom e.bijective)))

/-- Contraction along the actual completion map preserves every ideal power. -/
theorem comap_verticalStalkMap_maximalIdeal_pow (n : ℕ) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
    (maximalIdeal (P).adicCompletionIntegers ^ n).comap (verticalStalkMap d j x) =
      maximalIdeal S ^ n := by
  intro alg
  exact Ideal.ext (verticalStalkMap_mem_maximalIdeal_pow_iff d j x n)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
