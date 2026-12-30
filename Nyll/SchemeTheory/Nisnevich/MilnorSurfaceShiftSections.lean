/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceSeparation

/-! # Sections giving shifted ratios

Lift an element of the stalk ideal up to a unit, then prescribe the jet
of a denominator at one closed point and make it invertible at every
other selected point. On the boundary the resulting ratio is principal
wherever this denominator is invertible. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor

variable {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U)

theorem exists_lift_stalkIdeal (x : X) (hx : x ∈ U)
    {n : X.presheaf.stalk x} (hn : n ∈ I.stalkIdeal x) :
    ∃ (N : Γ(X, U)) (s : (X.presheaf.stalk x)ˣ),
      N ∈ I.ideal ⟨U, hU⟩ ∧ X.presheaf.germ U x hx N = n * s := by
  let y : U := ⟨x, hx⟩
  let P := (hU.primeIdealOf y).asIdeal
  let S := X.presheaf.stalk x
  let : Algebra Γ(X, U) S := TopCat.Presheaf.algebra_section_stalk X.presheaf y
  let : IsLocalization.AtPrime S P := hU.isLocalization_stalk y
  rw [I.stalkIdeal_eq_map_ideal x ⟨U, hU⟩ hx] at hn
  obtain ⟨⟨N, d⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl S).mp hn
  exact ⟨N, (IsLocalization.map_units S d).unit, N.property, he.symm⟩

include hU in
theorem exists_unit_jet_section (s : Set (Boundary I)) (hs : s.Finite)
    (hi : ∀ y ∈ s, y.val.val ∈ U) (x : Boundary I) (hx : x ∈ s)
    (a : X.presheaf.stalk x.val.val) (m : ℕ) :
    ∃ d : Γ(X, U), X.presheaf.germ U x.val.val (hi x hx) d - a ∈
      maximalIdeal (X.presheaf.stalk x.val.val) ^ m ∧
      ∀ y ∈ s, y ≠ x → y.val.val ∈ X.basicOpen d := by
  classical
  let : Finite s := hs
  let g := fun y : s => y.val.val.val
  have hg : Function.Injective g :=
    Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  let z : s := ⟨x, hx⟩
  let k : ∀ y : s, X.presheaf.stalk (g y) := fun _ => 1
  obtain ⟨d, hd⟩ := exists_section_jets hU g hg (fun y => y.val.val.property)
    (fun y => hi _ y.property) (Function.update (fun _ => 1) z m)
    (Function.update k z a)
  refine ⟨d, ?_, ?_⟩
  · simpa only [Function.update_self] using hd z
  · intro y hy he
    apply (X.mem_basicOpen d _ (hi y hy)).mpr
    have hne : (⟨y, hy⟩ : s) ≠ z := fun h => he (congrArg Subtype.val h)
    have h := hd ⟨y, hy⟩
    rw [Function.update_of_ne hne, Function.update_of_ne hne, pow_one] at h
    apply (residue_ne_zero_iff_isUnit _).mp
    have e := (residue_eq_zero_iff _).mpr h
    rw [map_sub, sub_eq_zero] at e
    rw [e]
    rw [show k ⟨y, hy⟩ = 1 from rfl, map_one]
    exact one_ne_zero

theorem mem_basicOpen_add_of_mem_ideal (d N : Γ(X, U)) (hN : N ∈ I.ideal ⟨U, hU⟩)
    (y : X) (hy : y ∈ I.support) (hd : y ∈ X.basicOpen d) :
    y ∈ X.basicOpen (d + N) := by
  have h := X.basicOpen_le d hd
  have hN' := I.germ_mem_stalkIdeal ⟨U, hU⟩ h hN
  have he := le_maximalIdeal (show I.stalkIdeal y ≠ ⊤ from
    fun he => (I.stalkIdeal_eq_top_iff.mp he) hy) hN'
  apply (X.mem_basicOpen _ _ h).mpr
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [map_add, map_add, (residue_eq_zero_iff _).mpr he, add_zero]
  exact (residue_ne_zero_iff_isUnit _).mpr ((X.mem_basicOpen _ _ h).mp hd)

variable [IsIntegral X]

theorem regularUnits_of_section [Nonempty U] {d : Γ(X, U)} {v : X.functionFieldˣ}
    (hv : (v : X.functionField) = X.germToFunctionField U d)
    {y : X} (hy : y ∈ X.basicOpen d) : v ∈ regularUnits y := by
  have h := X.basicOpen_le d hy
  have k := (X.mem_basicOpen d y h).mp hy
  exact (DVR.mem_principal _ _ _).mpr ⟨k.unit, Submodule.mem_top,
    (X.algebraMap_germ_eq_germToFunctionField h d).trans hv.symm⟩

theorem principalAt_of_shift [Nonempty U] {d N : Γ(X, U)} (hN : N ∈ I.ideal ⟨U, hU⟩)
    {w : X.functionFieldˣ} (hw : (w : X.functionField) * X.germToFunctionField U d =
      X.germToFunctionField U (d + N))
    {y : X} (hy : y ∈ I.support) (hd : y ∈ X.basicOpen d) :
    w ∈ principalAt I y := by
  refine principalAt_of_ratio I hU _ d ?_ hw y
    (mem_basicOpen_add_of_mem_ideal I hU d N hN y hy hd) hd
  rw [add_sub_cancel_left]
  exact hN

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
