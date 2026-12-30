/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Completion
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.NormQuotient
public import Nyll.ProCGroups.Completion.AbstractOpenSubgroups
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! # Open subgroups in unramified class field theory -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.IsClassFieldTheory

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {p : X ⟶ Spec (.of k)} [IsProper p] {x : Spec (.of Ω) ⟶ X}
    {q : Y ⟶ Spec (.of k)} [IsProper q] {y : Spec (.of L) ⟶ Y}
    (hp : IsClassFieldTheory p x)

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(x)

/-- Reciprocity gives an inclusion-preserving bijection between open
subgroups of the abelianized fundamental group and all finite-index
subgroups of the Chow group. -/
def subgroupEquiv : OpenSubgroup G ≃o {N : AddSubgroup (ChowZero p) // Finite (ChowZero p ⧸ N)} :=
  openPreimageOrderIso hp.completionEquiv (reciprocity p x) hp.dense hp.completionEquiv_apply

/-- The bijection takes inverse images along the actual reciprocity map. -/
theorem mem_subgroupEquiv (U : OpenSubgroup G) (a : ChowZero p) :
    a ∈ (hp.subgroupEquiv U).val ↔ (reciprocity p x a).toMul ∈ U :=
  mem_openPreimage (reciprocity p x) U a

/-- The subgroup attached to a finite-index subgroup of the Chow group
contains the Frobenius product of exactly its members. -/
theorem mem_subgroupEquiv_symm (N : AddSubgroup (ChowZero p)) [Finite (ChowZero p ⧸ N)]
    (a : ChowZero p) :
    (reciprocity p x a).toMul ∈ hp.subgroupEquiv.symm ⟨N, inferInstance⟩ ↔ a ∈ N := by
  rw [← hp.mem_subgroupEquiv, hp.subgroupEquiv.apply_symm_apply]

variable (hq : HasReciprocityImage q y) (f : Y ⟶ X) [IsProper f] (h : f ≫ p = q)

local notation "N" => AddMonoidHom.range (ChowZero.push q p f h)
local notation "R" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom
  (abelianFundamentalGroupHom y f x))

include hp hq h in
/-- The image of the abelianized fundamental group of the source is open.
This holds for proper maps, without a finite étale hypothesis. -/
theorem isOpen_abelian_image : IsOpen (R : Set G) := by
  have := hp.finite
  have : Finite (ChowZero p ⧸ N) := ChowZero.finite_quotient_push q p f h
  let e := hp.normQuotientEquiv hq f h
  have : Finite (G ⧸ R) := Finite.of_injective (fun a : G ⧸ R ↦ e.symm (Additive.ofMul a))
    (e.symm.injective.comp Additive.ofMul.injective)
  have : (R).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (isCompact_range (abelianFundamentalGroupHom y f x).continuous).isClosed

/-- The norm subgroup corresponds to the image of the fundamental group. -/
theorem subgroupEquiv_norm :
    (hp.subgroupEquiv ⟨R, hp.isOpen_abelian_image hq f h⟩).val = N := by
  apply AddSubgroup.ext
  intro a
  rw [hp.mem_subgroupEquiv]
  exact (hp.mem_norm_iff hq f h a).symm

include hp hq h in
/-- Comparing norm subgroups amounts to comparing the images on the
abelianized fundamental group. Neither source needs to be a cover. -/
theorem norm_le_iff_abelian_image_le
    {F : Type u} [Field F] [IsSepClosed F] {Z : Scheme.{u}} [IsIntegral Z]
    {r : Z ⟶ Spec (.of k)} [IsProper r] {w : Spec (.of F) ⟶ Z}
    (hr : HasReciprocityImage r w) (g : Z ⟶ X) [IsProper g] (hg : g ≫ p = r) :
    N ≤ (ChowZero.push r p g hg).range ↔
      R ≤ (abelianFundamentalGroupHom w g x).toMonoidHom.range := by
  rw [← hp.subgroupEquiv_norm hq f h, ← hp.subgroupEquiv_norm hr g hg]
  exact hp.subgroupEquiv.le_iff_le

end HigherDimensionalClassFieldTheory.IsClassFieldTheory
