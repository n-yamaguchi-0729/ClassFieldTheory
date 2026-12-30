/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitSystem
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.OpenCurve
public import Nyll.ProCGroups.Abelian.ComponentLift
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.BasisAtOne
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Finite congruence quotients of the abelianized fundamental group

Reduction to a finite congruence level kills the connected component.
Arithmetic reciprocity thus induces surjective maps from the abelianized
fundamental group, compatible with change of ideal. For a totally
complex field these maps separate points.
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
local notation "D" => Subgroup.connectedComponentOfOne C
local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => curveReciprocity K j z
local notation "B" => BoundaryIdeal K U

omit [IsIntegral X] [IsOpenImmersion j] in
theorem component_le_modulusReduction_ker (I : B) :
    D ≤ (modulusReduction K U I.val I.property.1 I.property.2).toMonoidHom.ker := by
  intro a ha
  have hc : Continuous (modulusReduction K U I.val I.property.1 I.property.2) :=
    (modulusReduction K U I.val I.property.1 I.property.2).continuous
  have h := hc.mapsTo_connectedComponent 1 ha
  rw [connectedComponent_eq_singleton, map_one, Set.mem_singleton_iff] at h
  exact h

/-- The quotient determined by the effective divisor of a boundary ideal. -/
def fundamentalModulusReduction (I : B) : Π →ₜ* ModulusClasses K I.val := by
  let p := ProCGroups.Abelian.reciprocityLift D
    (modulusReduction K U I.val I.property.1 I.property.2) (component_le_modulusReduction_ker K j I)
  exact { toMonoidHom := p.toMonoidHom.comp (curveEquiv K j z).symm.toMulEquiv.toMonoidHom
          continuous_toFun := p.continuous.comp (curveEquiv K j z).symm.continuous }

@[simp]
theorem fundamentalModulusReduction_curveReciprocity (I : B) (a : C) :
    fundamentalModulusReduction K j z I (ρ a) =
      modulusReduction K U I.val I.property.1 I.property.2 a := by
  let p := ProCGroups.Abelian.reciprocityLift D
    (modulusReduction K U I.val I.property.1 I.property.2) (component_le_modulusReduction_ker K j I)
  rw [← curveEquiv_mk]
  change p ((curveEquiv K j z).symm (curveEquiv K j z (QuotientGroup.mk a))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

theorem fundamentalModulusReduction_frobenius (I : B) (x : closedPoints X) :
    let := finite_residueField K j x
    fundamentalModulusReduction K j z I (closedPointFrobenius z x) =
      modulusReduction K U I.val I.property.1 I.property.2
        (cycles K j (ZeroCycle.point x)).toMul := by
  intro fin
  rw [← curveReciprocity_point K j z x, fundamentalModulusReduction_curveReciprocity]

theorem surjective_fundamentalModulusReduction (I : B) :
    Function.Surjective (fundamentalModulusReduction K j z I) := by
  intro x
  obtain ⟨a, rfl⟩ :=
    (isQuotientMap_modulusReduction K U I.val I.property.1 I.property.2).surjective x
  exact ⟨ρ a, fundamentalModulusReduction_curveReciprocity K j z I a⟩

theorem fundamentalModulusReduction_transition {I J : B} (h : I ≤ J) (g : Π) :
    mapModulusClasses K I.val (J := J.val) h I.property.1
      (fundamentalModulusReduction K j z I g) = fundamentalModulusReduction K j z J g := by
  obtain ⟨a, rfl⟩ := curveReciprocity_surjective K j z g
  rw [fundamentalModulusReduction_curveReciprocity, fundamentalModulusReduction_curveReciprocity]
  exact mapModulusClasses_reduction K U I.val I.property.1 I.property.2 h
    J.property.1 J.property.2 a

theorem compatible_fundamentalModulusReduction :
    (modulusSystem K U).CompatibleMaps
      (fun i => fundamentalModulusReduction K j z (OrderDual.ofDual i)) :=
  fun i k h => funext (fundamentalModulusReduction_transition K j z
    (I := OrderDual.ofDual k) (J := OrderDual.ofDual i) h)

variable [NumberField.IsTotallyComplex K]

/-- The finite congruence maps are cofinal among finite abelian étale quotients. -/
theorem exists_fundamentalModulusReduction_ker_le (S : Subgroup Π) (ho : IsOpen (S : Set Π)) :
    ∃ I : B, (fundamentalModulusReduction K j z I).toMonoidHom.ker ≤ S := by
  obtain ⟨I, hI, h, hle⟩ := exists_modulusReduction_ker_le K U (S.comap (ρ).toMonoidHom)
    (ho.preimage (ρ).continuous)
  let J : B := ⟨I, hI, h⟩
  refine ⟨J, ?_⟩
  intro g hg
  obtain ⟨a, rfl⟩ := curveReciprocity_surjective K j z g
  apply hle
  exact MonoidHom.mem_ker.mpr
    ((fundamentalModulusReduction_curveReciprocity K j z J a).symm.trans
      (MonoidHom.mem_ker.mp hg))

/-- All finite divisor levels together distinguish the elements of the abelianized
fundamental group. -/
theorem fundamentalModulusReduction_separates (g : Π)
    (h : ∀ I : B, fundamentalModulusReduction K j z I g = 1) : g = 1 := by
  have : TotallyDisconnectedSpace Π :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  by_contra hg
  have ho : IsOpen ({g}ᶜ : Set Π) := isClosed_singleton.isOpen_compl
  obtain ⟨N, hN⟩ := ProCGroups.ProC.exists_openNormalSubgroup_sub_open_nhds_of_one ho
    (show 1 ∈ ({g}ᶜ : Set Π) from Ne.symm hg)
  obtain ⟨I, hI⟩ := exists_fundamentalModulusReduction_ker_le K j z
    N.toSubgroup N.toOpenSubgroup.isOpen
  exact hN (hI (MonoidHom.mem_ker.mpr (h I))) rfl

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
