/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceCongruence
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePunctured
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceInterior
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeField
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineIdealSheaf

/-! # Local equations of a modulus on the punctured surface

The stalk ideal of the pulled-back ideal sheaf is the extension of the
original ideal to the height-one localization. Both its support and its
Milnor congruences can consequently be tested on the original ring.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry.Scheme TopologicalSpace Stacks.Chow
open Stacks.LocalCohomology

namespace AlgebraicGeometry.RingMilnor.Surface

/-- The defining ideal, transported from global sections to the local ring. -/
abbrev modulusIdeal {R : Type u} [CommRing R] (I : (Spec (.of R)).IdealSheafData) : Ideal R :=
  (specIdealSheafOrderIso R).symm I

theorem specIdealSheaf_modulusIdeal {R : Type u} [CommRing R]
    (I : (Spec (.of R)).IdealSheafData) : specIdealSheaf R (modulusIdeal I) = I :=
  (specIdealSheafOrderIso R).apply_symm_apply I

attribute [local instance] IsRegularLocalRing.isDomain

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)
    (I : (Spec (.of R)).IdealSheafData) (x : closedPoints (puncturedSpectrum R))

local notation "Y" => puncturedSpectrum R
local notation "j" => puncturedSpectrumInclusion R
local notation "P" => puncturedPointEquiv hdim x

theorem punctured_mem_support_iff :
    x.val ∈ (I.comap (j)).support ↔ modulusIdeal I ≤ (P).val.asIdeal := by
  rw [IdealSheafData.support_comap]
  change (j) x.val ∈ (I.support : Set (Spec (.of R))) ↔ _
  have he : (I.support : Set (Spec (.of R))) = PrimeSpectrum.zeroLocus (modulusIdeal I) :=
    (congrArg (fun J : (Spec (.of R)).IdealSheafData => (J.support : Set (Spec (.of R))))
      (specIdealSheaf_modulusIdeal I).symm).trans (coe_support_specIdealSheaf R _)
  rw [he]
  rfl

theorem punctured_stalkIdeal :
    (I.comap (j)).stalkIdeal x.val =
      ((modulusIdeal I).map (algebraMap R (At P))).map
        (puncturedStalkEquiv hdim x).symm.toRingHom := by
  have he : I.ideal ⟨⊤, isAffineOpen_top _⟩ =
      (modulusIdeal I).map (ΓSpecIso (CommRingCat.of R)).inv.hom :=
    (congrArg (fun J : (Spec (.of R)).IdealSheafData => J.ideal ⟨⊤, isAffineOpen_top _⟩)
      (specIdealSheaf_modulusIdeal I).symm).trans (ideal_specIdealSheaf_top _)
  rw [IdealSheafData.stalkIdeal_comap, I.stalkIdeal_eq_map_ideal _ ⟨⊤, isAffineOpen_top _⟩
    (show (j) x.val ∈ (⊤ : (Spec (.of R)).Opens) from trivial), he,
    Ideal.map_map, Ideal.map_map, Ideal.map_map]
  apply congrArg (fun f => (modulusIdeal I).map f)
  apply RingHom.ext
  intro r
  change (j).stalkMap x.val (StructureSheaf.toStalk R (P).val r) =
    (j).stalkMap x.val (StructureSheaf.stalkIso R (P).val (algebraMap R (At P) r))
  rw [AlgEquiv.commutes]
  rfl

theorem map_punctured_stalkIdeal :
    ((I.comap (j)).stalkIdeal x.val).map (puncturedStalkEquiv hdim x).toRingHom =
      (modulusIdeal I).map (algebraMap R (At P)) := by
  rw [punctured_stalkIdeal hdim, Ideal.map_map]
  have he : (puncturedStalkEquiv hdim x).toRingHom.comp
      (puncturedStalkEquiv hdim x).symm.toRingHom = RingHom.id _ :=
    RingHom.ext (puncturedStalkEquiv hdim x).apply_symm_apply
  rw [he, Ideal.map_id]

variable [IsIntegral (puncturedSpectrum R)]

theorem punctured_mem_fractionCongruence_iff (a : K (Y).functionField 2) :
    a ∈ fractionCongruence (Y).functionField ((I.comap (j)).stalkIdeal x.val) 2 ↔
      puncturedFunctionEquiv R a ∈ fractionCongruence (FractionRing R)
        ((modulusIdeal I).map (algebraMap R (At P))) 2 := by
  constructor
  · intro h
    rw [← map_punctured_stalkIdeal hdim I x]
    exact map_fractionCongruence_le (puncturedStalkEquiv hdim x).toRingHom
      (puncturedFieldEquiv R).toRingHom (puncturedFieldEquiv_stalk hdim x) _ _
      ⟨a, h, rfl⟩
  · intro h
    rw [punctured_stalkIdeal hdim]
    exact map_fractionCongruence_le (puncturedStalkEquiv hdim x).symm.toRingHom
      (puncturedFieldEquiv R).symm.toRingHom (fun r =>
        (puncturedFieldEquiv_stalk_symm hdim x r).symm) _ _
      ⟨_, h, (puncturedFunctionEquiv R).symm_apply_apply a⟩

end AlgebraicGeometry.RingMilnor.Surface
