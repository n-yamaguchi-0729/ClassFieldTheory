/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePrimeCorrection

/-! # Vanishing against a prime even with common factors

A power killing the target group lets us cancel the order of the first
entry on the prime of the second. Apply the ratio calculation after
this correction. -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (I : X.IdealSheafData) {A : Type v} [AddCommGroup A] (χ : SurfaceCharacters I A)
    (hχ : HasSurfaceModulus I χ) (hX : HasCommonAffine X)
    (hd : ∀ x : Boundary I, coheight x.val.val = 2)
    (hr : ∀ u v, ∑ᶠ x, surfaceCharacter I χ x (fieldPair u v) = 0)
    (hf : (boundaryGenerics I).Finite) (x : Boundary I)

local notation "F" => X.functionField
local notation "R" => X.presheaf.stalk x.val.val

include hχ hX hd hr hf in
theorem surfaceCharacter_prime_of_exponent {m : ℕ} (hm : 0 < m) (ht : ∀ z : A, m • z = 0)
    {u b : X.functionFieldˣ} (hu : GenericallyPrincipal I u) (hb : GenericallyRegular I b)
    {b₀ : R} (hp : Prime b₀) (eb : (b : F) = algebraMap (R) (F) b₀) :
    surfaceCharacter I χ x (fieldPair u b) = 0 := by
  let p := primeDivisor hp
  let q := pointOfHeightOnePrime p
  let : IsDiscreteValuationRing (X.presheaf.stalk q) :=
    Puncture.Branch.dvr (heightOnePrimeEquivCoheightOneGenerization x.val.val p)
  let t := X.presheaf.stalkSpecializes (pointOfHeightOnePrime_specializes p) b₀
  have htt : Irreducible t := irreducible_prime_specializes x.val.val hp
  have e : (b : F) = algebraMap (X.presheaf.stalk q) (F) t :=
    eb.trans (algebraMap_stalk_functionField_algebraMap
      (pointOfHeightOnePrime_specializes p) b₀).symm
  have hq := notMem_support_of_uniformizer I q (prime_not_closed _ (hd x) p) hb htt e
  obtain ⟨w, g, hw, ew, n, hn⟩ := exists_generic_correction I hX hf q hq hb htt e m hm u
  have hneg : (-1 : (F)ˣ) ∈ regularUnits x.val.val :=
    (DVR.mem_principal _ _ _).mpr ⟨-1, Submodule.mem_top, by
      rw [Units.val_neg, Units.val_one, map_neg, map_one, Units.val_neg, Units.val_one]⟩
  have hw' := fieldPair_correction (surfaceCharacter I χ x) ht ew
    (surfaceCharacter_regularUnits I χ hχ hX hd hr x hw hneg)
  have hu' : GenericallyPrincipal I (u / w ^ n) := fun η hη h =>
    Subgroup.div_mem _ (hu η hη h) (Subgroup.zpow_mem _ (hw η hη h) _)
  have h := surfaceCharacter_prime_regular I χ hχ hX hd hr hf x hu' hb hp eb hn
  rwa [fieldPair_div_left, fieldPair_zpow_left, map_sub, map_zsmul, hw', smul_zero, sub_zero] at h

include hχ hX hd hr hf in
theorem surfaceCharacter_prime [Finite A] {u b : X.functionFieldˣ}
    (hu : GenericallyPrincipal I u) (hb : GenericallyRegular I b)
    {b₀ : R} (hp : Prime b₀) (eb : (b : F) = algebraMap (R) (F) b₀) :
    surfaceCharacter I χ x (fieldPair u b) = 0 :=
  surfaceCharacter_prime_of_exponent I χ hχ hX hd hr hf x (m := Nat.card A)
    Nat.card_pos (fun _ => card_nsmul_eq_zero') hu hb hp eb

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
