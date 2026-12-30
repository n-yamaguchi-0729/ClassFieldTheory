/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceIncident

/-! # Integral numerators and denominators invertible along incident curves -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor

variable {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData) (x : X)

local notation "F" => X.functionField
local notation "R" => X.presheaf.stalk x
local notation "ι" => algebraMap (R) (F)

theorem regularUnits_of_germ {a : R} {u : X.functionFieldˣ} (ea : (u : F) = ι a) :
    u ∈ regularUnits x ↔ IsUnit a := by
  constructor
  · intro h
    obtain ⟨t, _, e⟩ := (DVR.mem_principal _ _ _).mp h
    exact IsFractionRing.injective (R) (F) (e.trans ea) ▸ t.isUnit
  · exact fun h => (DVR.mem_principal _ _ _).mpr ⟨h.unit, Submodule.mem_top, ea.symm⟩

theorem IncidentRegular.of_dvd {u v : X.functionFieldˣ} (hu : IncidentRegular I x u)
    {a b : R} (ea : (u : F) = ι a) (eb : (v : F) = ι b) (h : b ∣ a) :
    IncidentRegular I x v := by
  intro η hη he
  have e (t : R) : ι t = algebraMap (X.presheaf.stalk η) (F)
      (X.presheaf.stalkSpecializes he t) :=
    (algebraMap_stalk_functionField_algebraMap he t).symm
  apply (regularUnits_of_germ η (eb.trans (e b))).mpr
  exact isUnit_of_dvd_unit (map_dvd (X.presheaf.stalkSpecializes he).hom h)
    ((regularUnits_of_germ η (ea.trans (e a))).mp (hu η hη he))

section Affine

variable {U : X.Opens} [Nonempty U]

local notation "g" => X.germToFunctionField U

theorem germToFunctionField_ne_zero_of_basicOpen {a : Γ(X, U)} {y : X}
    (hy : y ∈ X.basicOpen a) : g a ≠ 0 := by
  have h := X.basicOpen_le a hy
  rw [← X.algebraMap_germ_eq_germToFunctionField h]
  exact (((X.mem_basicOpen _ _ _).mp hy).map _).ne_zero

theorem exists_affine_regular_ratio (hU : IsAffineOpen U) (s : Set X) (hs : s.Finite)
    (hmem : s ⊆ U) {v : X.functionFieldˣ} (hv : ∀ y ∈ s, v ∈ regularUnits y) :
    ∃ a b : Γ(X, U), g a ≠ 0 ∧ g b ≠ 0 ∧ (v : F) * g b = g a ∧
      s ⊆ X.basicOpen a ∧ s ⊆ X.basicOpen b := by
  rcases s.eq_empty_or_nonempty with he | h
  · obtain ⟨a, b, ha, hb, e⟩ := exists_affine_fraction hU v
    exact ⟨a, b, ha, hb, e, he ▸ Set.empty_subset _, he ▸ Set.empty_subset _⟩
  · have htop (y : X) (hy : y ∈ s) : v ∈ principalAt (⊤ : X.IdealSheafData) y := by
      unfold principalAt
      rw [IdealSheafData.stalkIdeal_top]
      exact hv y hy
    obtain ⟨a, b, _, e, ha, hb⟩ := exists_common_ratio hU s hs hmem _ v h htop
    obtain ⟨y, hy⟩ := h
    exact ⟨a, b, germToFunctionField_ne_zero_of_basicOpen (ha hy),
      germToFunctionField_ne_zero_of_basicOpen (hb hy), e, ha, hb⟩

end Affine

theorem exists_incident_ratio (hf : (boundaryGenerics I).Finite)
    {v : X.functionFieldˣ} (hv : IncidentRegular I x v) :
    ∃ (a b : R) (u w : X.functionFieldˣ), (u : F) = ι a ∧ (w : F) = ι b ∧
      v = u / w ∧ IncidentRegular I x u ∧ IncidentRegular I x w := by
  let V := X.affineCover.f (X.affineCover.idx x)
  let U := V.opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange V
  have hx : x ∈ U := X.affineCover.covers x
  let : Nonempty U := ⟨⟨_, hx⟩⟩
  let s := {η ∈ boundaryGenerics I | η ⤳ x}
  have hs : s.Finite := hf.subset fun _ h => h.1
  have hmem : s ⊆ U := fun _ h => h.2.mem_open U.isOpen hx
  obtain ⟨a, b, ha, hb, e, ha', hb'⟩ := exists_affine_regular_ratio hU s hs hmem
    (fun y h => hv y h.1 h.2)
  let u := Units.mk0 _ ha
  let w := Units.mk0 _ hb
  refine ⟨_, _, u, w, (X.algebraMap_germ_eq_germToFunctionField hx a).symm,
    (X.algebraMap_germ_eq_germToFunctionField hx b).symm, ?_, ?_, ?_⟩
  · apply Units.ext
    rw [Units.val_div_eq_div_val]
    exact (eq_div_iff hb).mpr e
  · exact fun _ h he => regularUnits_of_section rfl (ha' ⟨h, he⟩)
  · exact fun _ h he => regularUnits_of_section rfl (hb' ⟨h, he⟩)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
