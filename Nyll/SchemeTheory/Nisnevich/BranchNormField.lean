/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.BranchNormCongruence
public import Nyll.SchemeTheory.Nisnevich.BranchNormPrincipal

/-! # A lift supported at one unramified factor

For any nonzero element of the base field we find a fraction of
the finite extension supported, modulo the given congruences, at
a single unramified factor with equal residue field. Its field norm
recovers the prescribed element modulo the base congruence. -/

@[expose] public section

noncomputable section

universe u

open scoped nonZeroDivisors
open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.BranchNorm

open Module Algebra

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (T : MaximalSpectrum S → Type u) [∀ p, CommRing (T p)] [∀ p, Algebra S (T p)]
    [∀ p, IsLocalization.AtPrime (T p) p.asIdeal]
    [∀ p, Algebra R (T p)] [∀ p, IsScalarTower R S (T p)]
    [∀ p, IsDomain (T p)] [∀ p, IsDiscreteValuationRing (T p)]
    [IsDomain R] [IsDiscreteValuationRing R] [Module.Finite R S] [Module.Free R S]
    [Finite (MaximalSpectrum S)] [∀ p, IsLocalHom (algebraMap R (T p))]
    (hinj : ∀ p, Function.Injective (algebraMap R (T p)))
    (I : Ideal R) (hi : I ≠ ⊥) (ho : I ≠ ⊤)
    (p : MaximalSpectrum S)
    (hm : (maximalIdeal R).map (algebraMap R (T p)) = maximalIdeal (T p))
    (hs : Function.Surjective (ResidueField.map (algebraMap R (T p))))

local notation "J" q:max => I.map (algebraMap R (T q))

open DVR

variable [IsDomain S] (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L]
    [∀ q, Algebra (T q) L] [∀ q, IsScalarTower S (T q) L]

local notation "ν" => Units.map (norm K (S := L))
local notation "g" => Units.map (RingHom.toMonoidHom (algebraMap K L))

include hi ho hinj hm hs in
theorem exists_pointed_norm_lift_of_integral (x : Kˣ) (a : R) (hx : (x : K) = algebraMap R K a) :
    ∃ b : Lˣ, b / (g) x ∈ principal L (J p) ∧
      (∀ q ≠ p, b ∈ principal L (J q)) ∧ (ν) b / x ∈ principal K I := by
  have ha : a ≠ 0 := fun h => x.ne_zero (by rw [hx, h, map_zero])
  obtain ⟨w, ⟨u, hu, eu⟩, he, v, hv, ev⟩ :=
    exists_single_factor_units T hinj I hi ho p hm hs a ha
  let b := (g) x * unitInField (T p) L u
  have eb : (b : L) = algebraMap S L w := by
    change algebraMap K L (x : K) * algebraMap (T p) L (u : T p) = _
    rw [hx, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S (T p) L,
      eu, map_mul, IsScalarTower.algebraMap_apply R S (T p), ← IsScalarTower.algebraMap_apply S,
      ← IsScalarTower.algebraMap_apply]
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [show b / (g) x = unitInField (T p) L u from mul_div_cancel_left _ _]
    exact (mem_principal _ _ _).mpr ⟨u, hu, rfl⟩
  · intro q hq
    obtain ⟨t, ht, et⟩ := he q hq
    exact (mem_principal _ _ _).mpr ⟨t, ht, by
      rw [eb, IsScalarTower.algebraMap_apply S (T q) L, et]⟩
  · refine (mem_principal _ _ _).mpr ⟨v, hv, ?_⟩
    rw [Units.val_div_eq_div_val, eq_div_iff x.ne_zero]
    change _ = norm K (b : L)
    rw [eb, norm_field_algebraMap (R := R) K L, ev, map_mul, hx, mul_comm]

include hi ho hinj hm hs in
theorem exists_pointed_norm_lift (x : Kˣ) :
    ∃ b : Lˣ, b / (g) x ∈ principal L (J p) ∧
      (∀ q ≠ p, b ∈ principal L (J q)) ∧ (ν) b / x ∈ principal K I := by
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective R (x : K)
  have hb' := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero hb)
  have ha : algebraMap R K a ≠ 0 := by
    intro h
    exact x.ne_zero (by rw [← e, h, zero_div])
  let r := Units.mk0 (algebraMap R K a) ha
  let s := Units.mk0 (algebraMap R K b) hb'
  obtain ⟨u, hu, eu, nu⟩ := exists_pointed_norm_lift_of_integral T hinj I hi ho p hm hs K L r a rfl
  obtain ⟨v, hv, ev, nv⟩ := exists_pointed_norm_lift_of_integral T hinj I hi ho p hm hs K L s b rfl
  have hx : x = r / s := Units.ext (by rw [Units.val_div_eq_div_val]; exact e.symm)
  refine ⟨u / v, ?_, fun q h => (principal L _).div_mem (eu q h) (ev q h), ?_⟩
  · rw [hx, map_div, div_div_div_comm]
    exact (principal L _).div_mem hu hv
  · rw [hx, map_div, div_div_div_comm]
    exact (principal K _).div_mem nu nv

end AlgebraicGeometry.RingMilnor.BranchNorm
