/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePrimeRatio
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceCorrection

/-! # An auxiliary function with simple zero on a given branch

The function has prescribed generic congruences along the boundary.
Its Steinberg relation with the local prime is trivial modulo any
given exponent up to pairing with a unit. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData) (hX : HasCommonAffine X)
    (hf : (boundaryGenerics I).Finite) (q : X)

local notation "F" => X.functionField
local notation "R" => X.presheaf.stalk q

include hX hf in
theorem exists_modulus_section_unit (hq : q ∉ I.support) :
    ∃ g ∈ regularUnits q, ∀ η ∈ boundaryGenerics I, ∃ c ∈ I.stalkIdeal η,
      (g : F) = algebraMap (X.presheaf.stalk η) (F) c := by
  obtain ⟨U, hU, hmem⟩ := hX _ (hf.insert q)
  have hu := hmem (Set.mem_insert q _)
  let : Nonempty U := ⟨⟨_, hu⟩⟩
  have he : I.stalkIdeal q = ⊤ := I.stalkIdeal_eq_top_iff.mpr hq
  obtain ⟨N, s, hN, e⟩ := exists_lift_stalkIdeal I hU q hu
    (show (1 : R) ∈ I.stalkIdeal q from he.symm ▸ Submodule.mem_top)
  rw [one_mul] at e
  let g := DVR.unitInField (R) (F) s
  have eg : (g : F) = X.germToFunctionField U N := by
    change algebraMap (R) (F) s = _
    rw [← e, X.algebraMap_germ_eq_germToFunctionField]
  refine ⟨g, (DVR.mem_principal _ _ _).mpr ⟨s, Submodule.mem_top, rfl⟩, fun η hη => ?_⟩
  have h := hmem (Set.mem_insert_of_mem _ hη)
  exact ⟨_, I.germ_mem_stalkIdeal ⟨U, hU⟩ h hN,
    eg.trans (X.algebraMap_germ_eq_germToFunctionField h N).symm⟩

include hX hf in
theorem exists_generic_correction [IsDiscreteValuationRing (R)] (hq : q ∉ I.support)
    {b : X.functionFieldˣ} (hb : GenericallyRegular I b)
    {t : R} (ht : Irreducible t) (eb : (b : F) = algebraMap (R) (F) t)
    (m : ℕ) (hm : 0 < m) (u : X.functionFieldˣ) :
    ∃ w g : X.functionFieldˣ, GenericallyPrincipal I w ∧
      (w : F) * ((b : F) + (g : F) ^ m) = b ∧ ∃ n : ℤ, u / w ^ n ∈ principalAt I q := by
  obtain ⟨g, hg, eg⟩ := exists_modulus_section_unit I hX hf q hq
  obtain ⟨d, hd, ed⟩ := DVR.exists_regular_sum ht.not_isUnit eb hg m
  refine ⟨b / d, g, ?_, ?_, ?_⟩
  · intro η hη hn
    obtain ⟨c, hc, e⟩ := eg _ ⟨hη, hn⟩
    refine DVR.principal_ratio_of_sum _ (fun h => I.stalkIdeal_eq_top_iff.mp h hη)
      (hb _ hη hn) (Ideal.pow_mem_of_mem _ hc m hm) ?_
    rw [ed, e, map_pow]
  · rw [← ed, Units.val_div_eq_div_val, div_mul_cancel₀ _ d.ne_zero]
  · unfold principalAt
    rw [I.stalkIdeal_eq_top_iff.mpr hq]
    exact DVR.exists_div_zpow_regular ht eb hd u

variable [IsNoetherian X] [IsNormal X]

attribute [local instance] IsNormal.stalk_normal

omit [IsIntegral X] in
theorem irreducible_prime_specializes {b : R} (hb : Prime b) :
    Irreducible (X.presheaf.stalkSpecializes
      (pointOfHeightOnePrime_specializes (primeDivisor hb)) b) := by
  rw [← MulEquiv.irreducible_iff (Puncture.stalkPrimeEquiv q (primeDivisor hb)),
    Puncture.stalkPrimeEquiv_specializes]
  exact primeDivisor_uniformizer hb

omit [IsNoetherian X] [IsNormal X] in
theorem notMem_support_of_uniformizer (hc : q ∉ closedPoints X)
    {b : X.functionFieldˣ} (hb : GenericallyRegular I b)
    {t : R} (ht : Irreducible t) (eb : (b : F) = algebraMap (R) (F) t) :
    q ∉ I.support := by
  intro h
  obtain ⟨s, _, e⟩ := (DVR.mem_principal _ _ _).mp (hb q h hc)
  exact ht.not_isUnit ((IsFractionRing.injective (R) (F) (e.trans eb)) ▸ s.isUnit)

omit [IsIntegral X] [IsNoetherian X] [IsNormal X] in
theorem prime_not_closed (hd : coheight q = 2) (p : HeightOnePrime (R)) :
    pointOfHeightOnePrime p ∉ closedPoints X := by
  intro h
  have he : q = pointOfHeightOnePrime p :=
    (pointOfHeightOnePrime_specializes p).mem_closed h rfl
  rw [he, coheight_pointOfHeightOnePrime] at hd
  exact (by decide : (1 : ℕ∞) ≠ 2) hd

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
