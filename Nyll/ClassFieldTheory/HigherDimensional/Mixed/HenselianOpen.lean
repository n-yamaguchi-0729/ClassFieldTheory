/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianClasses
public import Nyll.ProCGroups.Topologies.DenseOpenQuotient

/-! # Kerz, Lemma 10.1. Henselizations and completions

Open subgroups correspond without any finiteness hypothesis. The
result for all complete Hausdorff targets keeps track of the maps,
including the reciprocity map to the abelian fundamental group. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian
attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- Restriction of an open subgroup. The inverse sends an open subgroup
of the henselian group to its unique open extension. -/
def henselianOpenEquiv :
    OpenAddSubgroup (Classes p) ≃o OpenAddSubgroup (HenselianClasses p) :=
  Presentation.openOrderIso (branch p) (centre p) (henselianSummands p)
    (branch_mem_henselian p) fun C => C.model.dense_henselian

theorem henselianOpenEquiv_apply (V : OpenAddSubgroup (Classes p)) :
    (henselianOpenEquiv p V).toAddSubgroup = V.toAddSubgroup.comap (henselianInclusion p) :=
  rfl

@[simp]
theorem mem_henselianOpenEquiv (V : OpenAddSubgroup (Classes p)) (a : HenselianClasses p) :
    a ∈ henselianOpenEquiv p V ↔ henselianInclusion p a ∈ V := Iff.rfl

@[simp]
theorem mem_henselianOpenEquiv_symm (U : OpenAddSubgroup (HenselianClasses p))
    (a : HenselianClasses p) :
    henselianInclusion p a ∈ (henselianOpenEquiv p).symm U ↔ a ∈ U := by
  rw [← mem_henselianOpenEquiv, OrderIso.apply_symm_apply]

/-- Every discrete quotient is the very same quotient on the complete
side. The equivalence is induced by the map on local coordinates. -/
def henselianQuotientEquiv (U : OpenAddSubgroup (HenselianClasses p)) :
    (HenselianClasses p ⧸ U.toAddSubgroup) ≃ₜ+
      (Classes p ⧸ ((henselianOpenEquiv p).symm U).toAddSubgroup) :=
  ProCGroups.denseOpenQuotientAddEquiv (henselianInclusion p)
    (continuous_henselianInclusion p) (dense_henselianInclusion p)
    U.toAddSubgroup ((henselianOpenEquiv p).symm U)
    (AddSubgroup.ext (mem_henselianOpenEquiv_symm p U))

@[simp]
theorem henselianQuotientEquiv_mk (U : OpenAddSubgroup (HenselianClasses p))
    (a : HenselianClasses p) :
    henselianQuotientEquiv p U (QuotientAddGroup.mk' U.toAddSubgroup a) =
      QuotientAddGroup.mk' ((henselianOpenEquiv p).symm U).toAddSubgroup
        (henselianInclusion p a) :=
  rfl

@[simp]
theorem henselianQuotientEquiv_symm_cycles (U : OpenAddSubgroup (HenselianClasses p))
    (d : ZeroCycle X) :
    (henselianQuotientEquiv p U).symm
        (QuotientAddGroup.mk' ((henselianOpenEquiv p).symm U).toAddSubgroup (cycles p d)) =
      QuotientAddGroup.mk' U.toAddSubgroup (henselianCycles p d) := by
  apply (henselianQuotientEquiv p U).injective
  rw [ContinuousAddEquiv.apply_symm_apply, henselianQuotientEquiv_mk, henselianInclusion_cycles]

variable (B : Type*) [AddCommGroup B] [UniformSpace B] [IsUniformAddGroup B]
    [CompleteSpace B] [T2Space B]

/-- Restrict a continuous homomorphism to the henselian group, or extend
it canonically in the other direction. -/
def henselianHomEquiv : (Classes p →ₜ+ B) ≃+ (HenselianClasses p →ₜ+ B) := by
  let i : HenselianClasses p →ₜ+ Classes p :=
    ⟨henselianInclusion p, continuous_henselianInclusion p⟩
  let r : (Classes p →ₜ+ B) →+ (HenselianClasses p →ₜ+ B) :=
    { toFun := fun g => g.comp i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  apply AddEquiv.ofBijective r
  constructor
  · intro f g he
    exact DFunLike.coe_injective ((dense_henselianInclusion p).equalizer
      f.continuous g.continuous (congrArg DFunLike.coe he))
  · intro φ
    obtain ⟨ψ, ⟨hc, he⟩, -⟩ := Presentation.existsUnique_extension
      (branch p) (centre p) (henselianSummands p) (branch_mem_henselian p)
      (fun C => C.model.dense_henselian) φ.toAddMonoidHom φ.continuous
    exact ⟨⟨ψ, hc⟩, DFunLike.coe_injective (funext fun x => DFunLike.congr_fun he x)⟩

@[simp]
theorem henselianHomEquiv_apply (f : Classes p →ₜ+ B) (x : HenselianClasses p) :
    henselianHomEquiv p B f x = f (henselianInclusion p x) := rfl

@[simp]
theorem henselianHomEquiv_symm_apply (g : HenselianClasses p →ₜ+ B) (x : HenselianClasses p) :
    (henselianHomEquiv p B).symm g (henselianInclusion p x) = g x := by
  rw [← henselianHomEquiv_apply, AddEquiv.apply_symm_apply]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
