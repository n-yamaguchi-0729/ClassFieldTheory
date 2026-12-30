/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitRealSigns
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimit

/-! # Finite ray class limits in the presence of real places

The full kernel of the finite-ideal limit is the finite image of the
real signs. In the complete arithmetic class group this amounts to
killing the connected component and the archimedean idèles. No choice
of signs at infinity is made in the divisor class system.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicGeometry.FiniteEtale
open ProCGroups.InverseSystems

variable {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ X)

local notation "U" => places K (Set.range j)
local notation "C" => Classes K U
local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => curveReciprocity K j z
local notation "B" => BoundaryIdeal K U

open RayClass IdeleGroup

local notation "R" => MonoidHom.range (curveSign K j z)
local notation "P" => fundamentalModulusLimit K j z

/-- The missing part of the fundamental group is exactly the image of real signs. -/
theorem fundamentalModulusLimit_ker : (P).toMonoidHom.ker = R := by
  apply le_antisymm
  · intro g hg
    by_contra hn
    have : TotallyDisconnectedSpace Π :=
      ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
        (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
    let W := (fun x : Π => x * g) ⁻¹' (R : Set Π)ᶜ
    have ho : IsOpen W := (finite_curveSign_range K j z).isClosed.isOpen_compl.preimage
      (continuous_id.mul continuous_const)
    have hw : 1 ∈ W := by
      change 1 * g ∉ R
      rwa [one_mul]
    obtain ⟨N, hN⟩ := ProCGroups.ProC.exists_openNormalSubgroup_sub_open_nhds_of_one ho hw
    let S := N.toSubgroup ⊔ R
    have hs : IsOpen (S : Set Π) :=
      Subgroup.isOpen_mono (show N.toSubgroup ≤ S from le_sup_left) N.toOpenSubgroup.isOpen
    obtain ⟨I, hI⟩ :=
      (exists_fundamentalModulusReduction_ker_le_iff K j z S hs).mpr le_sup_right
    have hh : g ∈ S := hI <| MonoidHom.mem_ker.mpr
      (congrArg ((modulusSystem K U).projection (OrderDual.toDual I)) (MonoidHom.mem_ker.mp hg))
    obtain ⟨n, h₁, a, h₂, he⟩ := Subgroup.mem_sup.mp hh
    apply hN (N.toSubgroup.inv_mem h₁)
    change n⁻¹ * g ∈ R
    rwa [← he, inv_mul_cancel_left]
  · intro g hg
    apply MonoidHom.mem_ker.mpr
    apply (modulusSystem K U).ext
    intro i
    let I := OrderDual.ofDual i
    let q := fundamentalModulusReduction K j z I
    have ho : IsOpen (q.toMonoidHom.ker : Set Π) :=
      (isOpen_discrete ({1} : Set (ModulusClasses K I.val))).preimage q.continuous
    have hle := (exists_fundamentalModulusReduction_ker_le_iff K j z q.toMonoidHom.ker ho).mp
      ⟨I, le_rfl⟩
    exact MonoidHom.mem_ker.mp (hle hg)

include z in
theorem modulusLimitReduction_ker :
    (modulusLimitReduction K U).toMonoidHom.ker =
      archimedeanClasses K U ⊔ Subgroup.connectedComponentOfOne C := by
  have he : (P).toMonoidHom.comp (ρ).toMonoidHom = (modulusLimitReduction K U).toMonoidHom :=
    MonoidHom.ext (fundamentalModulusLimit_curveReciprocity K j z)
  rw [← he, ← MonoidHom.comap_ker, fundamentalModulusLimit_ker, curveSign_range,
    Subgroup.comap_map_eq, curveReciprocity_ker]

include z in
theorem henselianModulusLimitReduction_ker :
    (henselianModulusLimitReduction K U).toMonoidHom.ker =
      (archimedeanClasses K U ⊔ Subgroup.connectedComponentOfOne C).comap
        (henselianClasses K U).subtype := by
  change ((modulusLimitReduction K U).toMonoidHom.comp (henselianClasses K U).subtype).ker = _
  rw [← MonoidHom.comap_ker, modulusLimitReduction_ker K j z]

/-- The finite signs are already trivial over a totally complex field. -/
theorem curveSign_range_eq_bot [NumberField.IsTotallyComplex K] : R = ⊥ := by
  rw [← fundamentalModulusLimit_ker]
  exact MonoidHom.ker_eq_bot _ (modulusLimitEquiv K j z).injective

/-- The finite-ideal limit for arbitrary number fields as a quotient by real signs. -/
def modulusLimitSignQuotientEquiv : (Π ⧸ R) ≃ₜ* (modulusSystem K U).inverseLimit :=
  ProCGroups.quotientComparison (QuotientGroup.mk' R) (P).toMonoidHom
    (QuotientGroup.isQuotientMap_mk _) (isQuotientMap_fundamentalModulusLimit K j z)
    ((QuotientGroup.ker_mk' _).trans (fundamentalModulusLimit_ker K j z).symm)

@[simp]
theorem modulusLimitSignQuotientEquiv_mk (g : Π) :
    modulusLimitSignQuotientEquiv K j z (QuotientGroup.mk g) = P g :=
  ProCGroups.quotientComparison_apply _ _ _ _ _ g

@[simp]
theorem modulusLimitSignQuotientEquiv_symm_reduction (a : C) :
    (modulusLimitSignQuotientEquiv K j z).symm (modulusLimitReduction K U a) =
      QuotientGroup.mk (ρ a) := by
  apply (modulusLimitSignQuotientEquiv K j z).symm_apply_eq.mpr
  rw [modulusLimitSignQuotientEquiv_mk, fundamentalModulusLimit_curveReciprocity]

/-- In classical finite ray coordinates, with the same real correction. -/
def rayLimitSignQuotientEquiv : (Π ⧸ R) ≃ₜ* (raySystem K U).inverseLimit :=
  (modulusLimitSignQuotientEquiv K j z).trans (modulusRayLimitEquiv K U)

@[simp]
theorem projection_rayLimitSignQuotientEquiv (I : B) (g : Π) :
    (raySystem K U).projection (OrderDual.toDual I)
      (rayLimitSignQuotientEquiv K j z (QuotientGroup.mk g)) =
        modulusRayEquiv K I.val (fundamentalModulusReduction K j z I g) := by
  change (raySystem K U).projection _ (modulusRayLimitEquiv K U
    (modulusLimitSignQuotientEquiv K j z (QuotientGroup.mk g))) = _
  rw [projection_modulusRayLimitEquiv, modulusLimitSignQuotientEquiv_mk,
    projection_fundamentalModulusLimit]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
