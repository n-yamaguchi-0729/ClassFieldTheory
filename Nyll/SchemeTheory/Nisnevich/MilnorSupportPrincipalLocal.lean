/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportApproximation
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Testing a principal unit at all branches

For a common fraction field, membership in the group of units
congruent to one modulo an ideal is detected in the localizations
at all maximal ideals. No choice of uniformizers is made.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

namespace Modification

open DVR

variable {S : Type u} [CommRing S]
    (A : MaximalSpectrum S → Type u) [∀ p, CommRing (A p)] [∀ p, Algebra S (A p)]
    [∀ p, IsLocalization.AtPrime (A p) p.asIdeal]
    (F : Type u) [Field F] [Algebra S F] [∀ p, Algebra (A p) F]
    [∀ p, IsScalarTower S (A p) F]

local notation "g" => algebraMap S F

private theorem exists_difference_of_local (J : Ideal S) (x : Fˣ)
    (hx : ∀ p, x ∈ principal F (J.map (algebraMap S (A p)))) :
    ∃ b ∈ J, g b = (x : F) - 1 := by
  let D : Ideal S :=
    { carrier := {s | ∃ b ∈ J, g b = ((x : F) - 1) * g s}
      zero_mem' := ⟨0, zero_mem _, by rw [map_zero, mul_zero]⟩
      add_mem' := by
        rintro s t ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
        exact ⟨a + b, add_mem ha hb, by rw [map_add, ea, eb, map_add, mul_add]⟩
      smul_mem' := by
        rintro t s ⟨a, ha, ea⟩
        exact ⟨a * t, J.mul_mem_right _ ha, by
          rw [smul_eq_mul, mul_comm t, map_mul, ea, map_mul, mul_assoc]⟩ }
  have hD : D = ⊤ := by
    by_contra hD
    obtain ⟨m, hm, he⟩ := Ideal.exists_le_maximal D hD
    let p : MaximalSpectrum S := ⟨m, hm⟩
    obtain ⟨u, hu, e⟩ := (mem_principal _ _ _).mp (hx p)
    obtain ⟨⟨b, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff p.asIdeal.primeCompl
      (A p)).mp hu
    apply s.property
    apply he
    refine ⟨b, b.property, ?_⟩
    change (u.val - 1) * algebraMap S (A p) s = algebraMap S (A p) b at hs
    rw [IsScalarTower.algebraMap_apply S (A p) F (b : S),
      IsScalarTower.algebraMap_apply S (A p) F (s : S), ← hs, map_mul, map_sub, e, map_one]
  obtain ⟨b, hb, eb⟩ := (show (1 : S) ∈ D from hD.symm ▸ Submodule.mem_top)
  exact ⟨b, hb, by rw [eb, map_one, mul_one]⟩

variable [IsFractionRing S F]

theorem mem_principal_iff_forall_localization (J : Ideal S) (x : Fˣ) :
    x ∈ principal F J ↔ ∀ p, x ∈ principal F (J.map (algebraMap S (A p))) := by
  constructor
  · intro hx p
    obtain ⟨u, hu, he⟩ := (mem_principal F J x).mp hx
    refine (mem_principal _ _ _).mpr ⟨Units.map (algebraMap S (A p)).toMonoidHom u, ?_, ?_⟩
    · change algebraMap S (A p) u - 1 ∈ _
      rw [← map_one (algebraMap S (A p)), ← map_sub]
      exact Ideal.mem_map_of_mem _ hu
    exact (IsScalarTower.algebraMap_apply S (A p) F _).symm.trans he
  intro hx
  obtain ⟨a, ha, ea⟩ := exists_difference_of_local A F J x hx
  obtain ⟨b, _, eb⟩ := exists_difference_of_local A F J x⁻¹ (fun p => inv_mem (hx p))
  have ea' : g (a + 1) = x := by rw [map_add, ea, map_one, sub_add_cancel]
  have hu : IsUnit (a + 1) := by
    apply IsUnit.of_mul_eq_one (b + 1)
    apply IsFractionRing.injective S F
    rw [map_mul, ea', map_add, eb, map_one, sub_add_cancel, Units.mul_inv]
  refine (mem_principal F J x).mpr ⟨hu.unit, ?_, by rwa [hu.unit_spec]⟩
  rw [hu.unit_spec, add_sub_cancel_right]
  exact ha

end Modification

end AlgebraicGeometry.RingMilnor
