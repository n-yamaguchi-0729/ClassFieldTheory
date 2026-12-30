/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.SuppliedSourceAbelianKernel

/-! # Normal generation at a supplied generic field of a smooth curve -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace

namespace EtaleFundamentalGroups.Inertia

variable {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X] {F : Type u} [Field F]
    (p : Spec (.of F) ⟶ X) [IsDominant p] [IsPreimmersion p]
    (Ω : Type u) [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]

/-- All normalization inertia elements above any point of the original
scheme are killed by the supplied generic Galois map. -/
theorem sourceAbsoluteStalkInertiaImage_le_ker (x : X) :
    sourceAbsoluteStalkInertiaImage p Ω x ≤
      (fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom.ker := by
  rw [← genericSourceAbsoluteGaloisEquiv_ker p Ω,
    ← absoluteStalkInertiaImage_map_genericSource p Ω x,
    canonicalFieldSourceAbsoluteGaloisHom_ker_stalk]
  apply Subgroup.map_mono
  apply (stalkNormalizationInertiaGenerators_subset_iff X _).mp _ x
  intro σ hσ
  exact (Subgroup.le_topologicalClosure _) (Subgroup.subset_normalClosure hσ)

/-- A closed normal subgroup of the supplied absolute Galois group
contains the full generic kernel if and only if it contains the inertia
subgroups at every closed point of the smooth curve. -/
theorem fieldSourceAbsoluteGaloisHom_ker_le_iff
    {k : Type u} [Field k] (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (N : Subgroup Gal(Ω/F)) [N.Normal] (hN : IsClosed (N : Set Gal(Ω/F))) :
    (fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom.ker ≤ N ↔
      ∀ x : closedPoints X, sourceAbsoluteStalkInertiaImage p Ω x.val ≤ N := by
  constructor
  · exact fun h x ↦ (sourceAbsoluteStalkInertiaImage_le_ker p Ω x.val).trans h
  intro h
  let E := genericSourceAbsoluteGaloisEquiv p Ω
  rw [← genericSourceAbsoluteGaloisEquiv_ker p Ω, Subgroup.map_le_iff_le_comap,
    canonicalFieldSourceAbsoluteGaloisHom_ker_stalk]
  refine Subgroup.topologicalClosure_minimal _ ?_ (hN.preimage E.continuous)
  apply Subgroup.normalClosure_le_normal
  apply (stalkNormalizationInertiaGenerators_subset_iff X _).mpr
  intro x
  by_cases hx : x = genericPoint X
  · subst x
    rw [absoluteStalkInertiaImage_genericPoint]
    exact bot_le
  rw [← Subgroup.map_le_iff_le_comap, absoluteStalkInertiaImage_map_genericSource p Ω]
  exact h ⟨x, mem_closedPoints_iff.mpr
    (AlgebraicCurve.isClosed_singleton_of_ne_genericPoint c x hx)⟩

end EtaleFundamentalGroups.Inertia
