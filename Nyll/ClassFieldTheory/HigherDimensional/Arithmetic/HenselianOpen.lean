/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Henselian
public import Nyll.ProCGroups.Topologies.DenseOpenQuotient
public import Nyll.ProCGroups.Topologies.DenseSubgroupPullback

/-! # Kerz 10.1 on opens of a number ring

Open subgroups pass to henselian classes by inverse image. The inverse
operation is closure of the image in the complete group.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

local notation "I" => IdeleGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)

local notation "C" => Classes K U
local notation "H" => henselianClasses K U

variable (hU : Uᶜ.Finite)

include hU in
theorem isOpen_closure_henselian (S : OpenSubgroup H) :
    IsOpen (((S.toSubgroup.map (H).subtype).topologicalClosure : Subgroup C) : Set C) := by
  obtain ⟨W, ho, he⟩ := isOpen_induced_iff.mp S.isOpen
  have hw : (1 : C) ∈ W := by
    change (1 : H) ∈ Subtype.val ⁻¹' W
    rw [he]
    exact S.one_mem
  apply Subgroup.isOpen_of_mem_nhds (g := (1 : C))
  refine Filter.mem_of_superset (ho.mem_nhds hw) ?_
  have hd : DenseRange (H).subtype := (dense_henselianClasses K U hU).denseRange_subtypeVal
  have he' : (H).subtype ⁻¹' W = (S : Set H) := he
  have hh := hd.subset_closure_image_preimage_of_isOpen ho
  rw [he'] at hh
  exact hh

theorem comap_closure_henselian (S : OpenSubgroup H) :
    (S.toSubgroup.map (H).subtype).topologicalClosure.comap (H).subtype = S.toSubgroup := by
  apply SetLike.coe_injective
  exact (IsEmbedding.subtypeVal.closure_eq_preimage_closure_image (S : Set H)).symm.trans
    S.isClosed.closure_eq

/-- The open subgroup correspondence and order comparison on both sides. -/
def henselianOpenEquiv : OpenSubgroup C ≃o OpenSubgroup H where
  toFun := OpenSubgroup.comap (H).subtype continuous_subtypeVal
  invFun S := ⟨(S.toSubgroup.map (H).subtype).topologicalClosure,
    isOpen_closure_henselian K U hU S⟩
  left_inv T := by
    apply OpenSubgroup.ext
    intro x
    change x ∈ ((T.toSubgroup.comap (H).subtype).map (H).subtype).topologicalClosure ↔ x ∈ T
    have hd := (dense_henselianClasses K U hU).denseRange_subtypeVal
    exact ⟨fun hx => closure_minimal (Subgroup.map_comap_le (H).subtype T.toSubgroup)
        T.isClosed hx,
      fun hx => hd.subset_closure_image_preimage_of_isOpen T.isOpen hx⟩
  right_inv S := OpenSubgroup.ext fun x => SetLike.ext_iff.mp (comap_closure_henselian K U S) x
  map_rel_iff' := ProCGroups.openSubgroup_comap_le_comap_iff (H).subtype
    (dense_henselianClasses K U hU).denseRange_subtypeVal _ _

theorem henselianOpenEquiv_apply (T : OpenSubgroup C) :
    (henselianOpenEquiv K U hU T).toSubgroup = T.toSubgroup.comap (H).subtype := rfl

theorem henselianOpenEquiv_symm_apply (S : OpenSubgroup H) :
    ((henselianOpenEquiv K U hU).symm S).toSubgroup =
      (S.toSubgroup.map (H).subtype).topologicalClosure := rfl

/-- The quotient by any open subgroup can be computed in henselian
coordinates. -/
def henselianOpenQuotient (T : OpenSubgroup C) :
    (H ⧸ (henselianOpenEquiv K U hU T).toSubgroup) ≃ₜ* (C ⧸ T.toSubgroup) :=
  ProCGroups.denseOpenQuotientEquiv (H).subtype continuous_subtypeVal
    (dense_henselianClasses K U hU).denseRange_subtypeVal _ T rfl

@[simp]
theorem henselianOpenQuotient_mk (T : OpenSubgroup C) (a : H) :
    henselianOpenQuotient K U hU T (QuotientGroup.mk a) = QuotientGroup.mk a.val := rfl

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
