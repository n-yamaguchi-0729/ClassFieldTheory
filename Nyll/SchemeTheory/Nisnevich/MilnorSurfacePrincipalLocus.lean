/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceTransfer
public import Nyll.SchemeTheory.Divisors.LocalComplement
public import Nyll.SchemeTheory.Topology.SurfaceBoundary

/-! # The locus where a rational function satisfies a modulus

A rational function congruent to one at each nonclosed point of the
boundary satisfies the congruence at all but finitely many closed points.
This follows from openness and needs no normality assumption. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor

variable {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData)

local notation "F" => X.functionField

/-- Principal units with the prescribed modulus at a point. -/
abbrev principalAt (x : X) := DVR.principal (F) (I.stalkIdeal x)

variable {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] {u : X.functionFieldˣ}

theorem principalAt_of_ratio (a b : Γ(X, U)) (hI : a - b ∈ I.ideal ⟨U, hU⟩)
    (hr : (u : F) * X.germToFunctionField U b = X.germToFunctionField U a)
    (x : X) (ha : x ∈ X.basicOpen a) (hb : x ∈ X.basicOpen b) :
    u ∈ principalAt I x := by
  have hx : x ∈ U := X.basicOpen_le a ha
  have h := (X.mem_basicOpen a x hx).mp ha
  have k := (X.mem_basicOpen b x hx).mp hb
  refine (DVR.mem_principal _ _ _).mpr ⟨h.unit * k.unit⁻¹, ?_, ?_⟩
  · have hm := (I.stalkIdeal x).mul_mem_right (↑k.unit⁻¹)
      (I.germ_mem_stalkIdeal ⟨U, hU⟩ hx hI)
    rw [map_sub, sub_mul] at hm
    rw [Units.val_mul, h.unit_spec]
    exact (show (X.presheaf.germ U x hx a) * (↑k.unit⁻¹) - 1 ∈ I.stalkIdeal x from by
      have e : X.presheaf.germ U x hx b * (↑k.unit⁻¹) = 1 := k.unit.mul_inv
      rw [e] at hm
      exact hm)
  · apply mul_right_cancel₀
      ((k.map (algebraMap (X.presheaf.stalk x) (F))).ne_zero)
    change algebraMap _ _ _ * algebraMap _ _ (k.unit : X.presheaf.stalk x) = _
    rw [← map_mul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one, h.unit_spec,
      X.algebraMap_germ_eq_germToFunctionField, X.algebraMap_germ_eq_germToFunctionField, hr]

theorem exists_ratio_of_principalAt (x : X) (hx : x ∈ U) (hu : u ∈ principalAt I x) :
    ∃ a b : Γ(X, U), a - b ∈ I.ideal ⟨U, hU⟩ ∧
      (u : F) * X.germToFunctionField U b = X.germToFunctionField U a ∧
      x ∈ X.basicOpen a ∧ x ∈ X.basicOpen b := by
  let y : U := ⟨x, hx⟩
  let P := (hU.primeIdealOf y).asIdeal
  let S := X.presheaf.stalk x
  let : Algebra Γ(X, U) S := TopCat.Presheaf.algebra_section_stalk X.presheaf y
  let : IsLocalization.AtPrime S P := hU.isLocalization_stalk y
  obtain ⟨v, hv, hv'⟩ := (DVR.mem_principal _ _ _).mp hu
  rw [I.stalkIdeal_eq_map_ideal x ⟨U, hU⟩ hx] at hv
  obtain ⟨⟨c, b⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl S).mp hv
  let a := (c : Γ(X, U)) + (b : Γ(X, U))
  have e : (v : S) * X.presheaf.germ U x hx b = X.presheaf.germ U x hx a := by
    change (v : S) * algebraMap Γ(X, U) S b = algebraMap Γ(X, U) S a
    rw [show a = _ from rfl, map_add]
    rw [sub_mul, one_mul, sub_eq_iff_eq_add] at he
    exact he
  have hb : IsUnit (X.presheaf.germ U x hx b) := IsLocalization.map_units S b
  refine ⟨a, b, ?_, ?_, (X.mem_basicOpen a x hx).mpr (e ▸ (v.isUnit.mul hb)),
    (X.mem_basicOpen _ x hx).mpr hb⟩
  · rw [show a = _ from rfl, add_sub_cancel_right]
    exact c.property
  · rw [← X.algebraMap_germ_eq_germToFunctionField hx,
      ← X.algebraMap_germ_eq_germToFunctionField hx, ← hv', ← map_mul, e]

theorem isOpen_principalAt (u : X.functionFieldˣ) : IsOpen {x : X | u ∈ principalAt I x} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  let V := X.affineCover.f (X.affineCover.idx x)
  let U := V.opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange V
  have hmem : x ∈ U := X.affineCover.covers x
  let : Nonempty U := ⟨⟨x, hmem⟩⟩
  obtain ⟨a, b, hI, hr, ha, hb⟩ := exists_ratio_of_principalAt I hU x hmem hx
  exact ⟨↑(X.basicOpen a) ∩ ↑(X.basicOpen b), fun z hz =>
    principalAt_of_ratio I hU a b hI hr z hz.1 hz.2, (X.basicOpen a).isOpen.inter
      (X.basicOpen b).isOpen, ha, hb⟩

/-- The condition on rational functions at the generic points of all boundary curves. -/
def GenericallyPrincipal (u : X.functionFieldˣ) : Prop :=
  ∀ x ∈ I.support, x ∉ closedPoints X → u ∈ principalAt I x

theorem GenericallyPrincipal.finite_exceptions [IsNoetherian X] (hu : GenericallyPrincipal I u) :
    {x : X | x ∈ I.support ∧ u ∉ principalAt I x}.Finite := by
  apply finite_of_isClosed_of_subset_closedPoints
    (I.support.isClosed.inter (isOpen_principalAt I u).isClosed_compl)
  exact fun x hx => by
    by_contra h
    exact hx.2 (hu x hx.1 h)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
