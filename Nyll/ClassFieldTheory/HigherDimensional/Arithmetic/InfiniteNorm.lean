/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.BoundaryClasses
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormSubgroup
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.AbelianConductorExactness

/-! # Archimedean components and complete splitting of the real places -/

public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open NumberField GlobalClassFieldTheory GlobalClassFieldTheory.GlobalClassFields

/-- An idèle supported at infinity is the product of its one-place idèles. -/
theorem prod_infinitePlaceIdele (a : IdeleGroup K)
    (ha : IdeleGroup.finiteCoordinates a = 1) :
    ∏ v : InfinitePlace K, IdeleGroup.infinitePlaceIdele v
      (IdeleGroup.infiniteComponent v a) = a := by
  classical
  apply NumberField.IdeleGroup.ext
  · intro w
    rw [map_prod, Finset.prod_eq_single w]
    · exact IdeleGroup.infinitePlaceIdele_infiniteComponent_same w _
    · intro v _ hv
      exact IdeleGroup.infinitePlaceIdele_infiniteComponent_of_ne _ _ _ (Ne.symm hv)
    · simp only [Finset.mem_univ, not_true_eq_false, IdeleGroup.infiniteComponent_apply,
        IsEmpty.forall_iff]
  · intro w
    rw [map_prod, Finset.prod_eq_one (fun v _ =>
      IdeleGroup.infinitePlaceIdele_finiteComponent v w _)]
    change 1 = FiniteIdeleGroup.component w (IdeleGroup.finiteCoordinates a)
    rw [ha, map_one]

variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L]

/-- The full infinite idèle group is killed by the Artin map of the
extension exactly when no real place becomes complex. -/
theorem infinite_le_norm_iff :
    (∀ a : IdeleGroup K, IdeleGroup.finiteCoordinates a = 1 →
      IdeleGroup.toStandardClass K a ∈ (ideleClassNorm K L).range) ↔
      ∀ v : InfinitePlace K, v.IsUnramifiedIn L := by
  constructor
  · intro h v
    rw [← infiniteTensorNormSubgroup_eq_top_iff_isUnramifiedIn]
    apply top_unique
    intro x _
    exact (Reciprocity.infinitePlaceIdeleClass_mem_ideleClassNorm_range_iff v x).mp
      (h _ (IdeleGroup.finiteCoordinates_infinitePlaceIdele v x))
  · intro h a ha
    rw [← prod_infinitePlaceIdele K a ha, map_prod]
    refine (ideleClassNorm K L).range.prod_mem (t := Finset.univ)
      (f := fun v : InfinitePlace K => IdeleGroup.toStandardClass K
        (IdeleGroup.infinitePlaceIdele v (IdeleGroup.infiniteComponent v a))) ?_
    intro v _
    rw [IdeleGroup.toStandardClass_infinitePlaceIdele,
      Reciprocity.infinitePlaceIdeleClass_mem_ideleClassNorm_range_iff,
      (infiniteTensorNormSubgroup_eq_top_iff_isUnramifiedIn v).mpr (h v)]
    exact Subgroup.mem_top _

/-- For a cover of the full scheme of integers the finite-place condition
is already imposed. The remaining obstruction to descent is archimedean. -/
theorem boundaryClasses_le_norm_iff
    (U : Set (HeightOneSpectrum (𝓞 K))) (hU : U = Set.univ)
    (H : Subgroup (Classes K U))
    (hH : H.comap (fromIdeleClass K U).toMonoidHom = (ideleClassNorm K L).range) :
    boundaryClasses K U ≤ H ↔ ∀ v : InfinitePlace K, v.IsUnramifiedIn L := by
  subst U
  rw [boundaryClasses_univ, ← infinite_le_norm_iff, ← hH, archimedean,
    Subgroup.map_le_iff_le_comap]
  rfl

open InfinitePlace in
omit [NumberField K] [NumberField L] [FiniteDimensional K L] [IsAbelianGalois K L] in
/-- A criterion independent of the choice of a representative embedding of a place. -/
theorem isUnramifiedIn_iff_real_embeddings :
    (∀ v : InfinitePlace K, v.IsUnramifiedIn L) ↔
      ∀ φ : L →+* ℂ, ComplexEmbedding.IsReal (φ.comp (algebraMap K L)) →
        ComplexEmbedding.IsReal φ := by
  have hu (φ : L →+* ℂ) :
      (mk φ).IsUnramified K ↔ (ComplexEmbedding.IsReal (φ.comp (algebraMap K L)) →
        ComplexEmbedding.IsReal φ) := by
    rw [isUnramified_iff, ← not_isReal_iff_isComplex, comap_mk, isReal_mk_iff, isReal_mk_iff,
      or_comm, imp_iff_not_or]
  constructor
  · intro h φ
    exact (hu φ).mp (h _ _ rfl)
  · intro h v w _
    rw [← mk_embedding w]
    exact (hu _).mpr (h _)

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
