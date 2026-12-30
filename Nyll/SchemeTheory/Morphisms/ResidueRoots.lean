/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ClosedPointResidue
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import StacksCore.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.Data.Fintype.Order

/-! # Bounds on roots of unity in finite-type residue fields -/

public section

universe u

namespace AlgebraicGeometry

private theorem exists_root_bound (K L : Type u) [Field K] [Finite K] [Field L]
    [Algebra K L] [Algebra.EssFiniteType K L] :
    ∃ N : ℕ, ∀ ℓ > N, ¬ ∃ ζ : L, IsPrimitiveRoot ζ ℓ := by
  let E := algebraicClosure K L
  have : Finite E := Module.finite_of_finite K
  refine ⟨Nat.card E, ?_⟩
  rintro ℓ hℓ ⟨ζ, hζ⟩
  have ha : _root_.IsIntegral K ζ :=
    _root_.IsIntegral.of_pow (Nat.zero_le _ |>.trans_lt hℓ)
      (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  let u : E := ⟨ζ, mem_algebraicClosure_iff'.mpr ha⟩
  have hu : IsPrimitiveRoot u ℓ :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val)
      (show IsPrimitiveRoot (E.val u) ℓ from hζ) E.val.injective
  exact hℓ.not_ge (hu.eq_orderOf ▸ orderOf_le_card (x := u))

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]

include p in
/-- A finite set of arbitrary scheme points admits a common bound on
the order of a root of unity in their residue fields. -/
theorem Scheme.Hom.exists_residue_root_bound {ι : Type*} [Finite ι] (x : ι → X) :
    ∃ N : ℕ, ∀ ℓ > N, ∀ i, ¬ ∃ ζ : X.residueField (x i), IsPrimitiveRoot ζ ℓ := by
  have h (i : ι) : ∃ N : ℕ, ∀ ℓ > N,
      ¬ ∃ ζ : X.residueField (x i), IsPrimitiveRoot ζ ℓ := by
    let K := (Spec (.of k)).residueField (p (x i))
    have : Finite K := Finite.of_equiv k
      (Scheme.Spec.residueFieldIsoOfField (p (x i))).commRingCatIsoToRingEquiv.symm.toEquiv
    let : Algebra K (X.residueField (x i)) := (p.residueFieldMap (x i)).hom.toAlgebra
    have : Algebra.EssFiniteType K (X.residueField (x i)) :=
      RingHom.essFiniteType_algebraMap.mp
        (RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap p (x i)))
    exact exists_root_bound K _
  choose N hn using h
  obtain ⟨m, hm⟩ := Finite.bddAbove_range N
  exact ⟨m, fun ℓ hℓ i => hn i ℓ ((hm (Set.mem_range_self i)).trans_lt hℓ)⟩

end AlgebraicGeometry
