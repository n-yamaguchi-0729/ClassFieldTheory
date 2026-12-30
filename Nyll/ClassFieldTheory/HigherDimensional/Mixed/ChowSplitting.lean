/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.KatoSaito
public import Nyll.ClassFieldTheory.HigherDimensional.NormIsomorphism

/-! # Norms of real-split covers in ordinary zero-cycle groups -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [IsProper p] [IsDominant p] (hX : IsRegular X)

section

variable (V : FiniteEtale X) [IsGalois V] [IsMulCommutative (Aut V)]

include hX

/-- The boundary vanishes in a deck quotient exactly when every real
point splits completely in the corresponding abelian cover. -/
theorem boundary_le_norm_iff_splits :
    boundary p ≤ normSubgroup p V ↔ SplitsAtRealPoints V.hom := by
  have := connectedSpace_left_of_isConnected V
  let z := X.algClosedPointHom (Classical.arbitrary X)
  let y := V.left.algClosedPointHom (Classical.arbitrary V.left)
  let R := (abelianFundamentalGroupHom (Y := X) y V.hom z).toMonoidHom.range.toAddSubgroup
  have he : normSubgroup p V = R.comap (reciprocity p z) :=
    AddSubgroup.ext (mem_normSubgroup_iff p hX z V y)
  rw [he, ← AddSubgroup.map_le_iff_le_comap,
    (arithmeticSequence_of_dominant p hX z).boundary_map, realInertia_le_iff_splits]

theorem chowNorm_comap (hs : SplitsAtRealPoints V.hom) :
    (chowNorm p V).comap (toChowZero p) = normSubgroup p V :=
  (toChowZero_comap_norm p V).trans
    (sup_of_le_left ((boundary_le_norm_iff_splits p hX V).mpr hs))

/-- Covers are ordered by reverse inclusion of Chow norms, provided
the target cover is abelian and real-split. The source is arbitrary. -/
theorem hom_iff_chowNorm_le (hs : SplitsAtRealPoints V.hom)
    (W : FiniteEtale X) [ConnectedSpace W.left] :
    Nonempty (W ⟶ V) ↔ chowNorm p W ≤ chowNorm p V := by
  rw [hom_iff_normSubgroup_le p hX W V, show
    chowNorm p W = (normSubgroup p W).map (toChowZero p) from (toChowZero_norm p W).symm,
    AddSubgroup.map_le_iff_le_comap, chowNorm_comap p hX V hs]

theorem iso_iff_chowNorm_eq (hs : SplitsAtRealPoints V.hom)
    (W : FiniteEtale X) [IsGalois W] [IsMulCommutative (Aut W)]
    (ht : SplitsAtRealPoints W.hom) :
    Nonempty (V ≅ W) ↔ chowNorm p V = chowNorm p W := by
  rw [iso_iff_norm_eq V W p hX]
  constructor
  · intro h
    exact (toChowZero_norm p V).symm.trans
      ((congrArg (AddSubgroup.map (toChowZero p)) h).trans (toChowZero_norm p W))
  · intro h
    rw [← chowNorm_comap p hX V hs, ← chowNorm_comap p hX W ht, h]

end

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
