/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.ExtendedOrder

/-! # Generic fields and the two orders of a separating parameter -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial
open scoped IntermediateField

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The two normal orders of one separating rational parameter have equal
polynomial rank, since they have the same rational function subfield. -/
theorem exists_reciprocal_orders {t : K} (ht : Transcendental k t)
    [hf : FiniteDimensional k⟮t⟯ K] [hs : Algebra.IsSeparable k⟮t⟯ K] :
    ∃ O Q : LineOrder k K, parameter k O.A K * parameter k Q.A K = 1 ∧
      Module.finrank k[X] O.A = Module.finrank k[X] Q.A := by
  have he : k⟮t⁻¹⟯ = k⟮t⟯ := by
    apply le_antisymm
    · exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (k⟮t⟯.inv_mem (IntermediateField.mem_adjoin_simple_self k t)))
    · apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      simpa using k⟮t⁻¹⟯.inv_mem (IntermediateField.mem_adjoin_simple_self k t⁻¹)
  have hi : Transcendental k t⁻¹ := fun h ↦ ht (IsAlgebraic.inv_iff.mp h)
  have : FiniteDimensional k⟮t⁻¹⟯ K := he.symm ▸ hf
  have : Algebra.IsSeparable k⟮t⁻¹⟯ K := he.symm ▸ hs
  obtain ⟨O, hO, hO'⟩ := exists_line_order ht
  obtain ⟨Q, hQ, hQ'⟩ := exists_line_order hi
  refine ⟨O, Q, ?_, ?_⟩
  · rw [hO, hQ, mul_inv_cancel₀ ht.ne_zero]
  · rw [hO', hQ', he]

variable {O : LineOrder k K} {L M : Type u} [Field L] [Field M] [Algebra k L] [Algebra k M]
  [Algebra K L] [Algebra K M]

/-- An isomorphism over the chart induces an isomorphism over the original
function field, with the given structure maps. -/
def ExtendedOrder.genericEquiv (D : ExtendedOrder O L) (E : ExtendedOrder O M)
    (e : D.C.A ≃ₐ[O.A] E.C.A) : L ≃ₐ[K] M := by
  let : Algebra O.A L := ((algebraMap K L).comp (algebraMap O.A K)).toAlgebra
  let : Algebra O.A M := ((algebraMap K M).comp (algebraMap O.A K)).toAlgebra
  have : IsScalarTower O.A D.C.A L := IsScalarTower.of_algebraMap_eq fun a ↦ (D.commutes a).symm
  have : IsScalarTower O.A E.C.A M := IsScalarTower.of_algebraMap_eq fun a ↦ (E.commutes a).symm
  let f : L ≃ₐ[O.A] M := IsFractionRing.algEquivOfAlgEquiv e
  have hf (x : K) : f (algebraMap K L x) = algebraMap K M x := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective O.A x
    rw [map_div₀, map_div₀, map_div₀ (algebraMap K M)]
    exact congrArg₂ (· / ·) (f.commutes a) (f.commutes b)
  exact { f.toRingEquiv with
    map_smul' := fun c x ↦ by
      change f (c • x) = c • f x
      rw [Algebra.smul_def, map_mul, hf, Algebra.smul_def] }

end Algebra.CurveCovers
