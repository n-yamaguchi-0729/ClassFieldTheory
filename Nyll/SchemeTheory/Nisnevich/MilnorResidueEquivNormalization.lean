/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormResidue

/-! # Transporting normalized branches along isomorphisms of local rings -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open IsLocalRing Stacks.Chow

namespace ResidueEquiv

variable {A B F E : Type u} [CommRing A] [CommRing B] [Field F] [Field E]
    [Algebra A F] [Algebra B E] (e : A ≃+* B) (f : F ≃+* E)
    (h : (algebraMap B E).comp e.toRingHom = f.toRingHom.comp (algebraMap A F))

local notation "S" => integralClosure A F
local notation "T" => integralClosure B E

include h in
theorem symm_square :
    (algebraMap A F).comp e.symm.toRingHom = f.symm.toRingHom.comp (algebraMap B E) := by
  ext b
  apply f.injective
  change f (algebraMap A F (e.symm b)) = f (f.symm (algebraMap B E b))
  rw [f.apply_symm_apply]
  exact (DFunLike.congr_fun h (e.symm b)).symm.trans
    (congrArg (algebraMap B E) (e.apply_symm_apply b))

/-- The field equivalence maps integral elements bijectively to integral elements. -/
def normalization : (S) ≃+* (T) where
  toFun a := ⟨f a.val, IsIntegral.map_of_comp_eq e.toRingHom f.toRingHom h a.property⟩
  invFun b := ⟨f.symm b.val, IsIntegral.map_of_comp_eq e.symm.toRingHom f.symm.toRingHom
    (symm_square e f h) b.property⟩
  left_inv a := Subtype.ext (f.symm_apply_apply a.val)
  right_inv b := Subtype.ext (f.apply_symm_apply b.val)
  map_mul' a b := Subtype.ext (map_mul f a.val b.val)
  map_add' a b := Subtype.ext (map_add f a.val b.val)

theorem normalization_algebraMap (a : A) :
    normalization e f h (algebraMap A (S) a) = algebraMap B (T) (e a) :=
  Subtype.ext (DFunLike.congr_fun h a).symm

/-- The induced equivalence of the maximal spectra of the normalizations. -/
def indices : MaximalSpectrum (S) ≃ MaximalSpectrum (T) :=
  let g := normalization e f h
  { toFun := fun m => ⟨m.asIdeal.map g.toRingHom,
      (Ideal.isMaximal_map_iff_of_bijective _ g.bijective).mpr m.isMaximal⟩
    invFun := fun m => ⟨m.asIdeal.comap g.toRingHom,
      (Ideal.isMaximal_comap_iff_of_bijective _ g.bijective).mpr m.isMaximal⟩
    left_inv := fun _ => MaximalSpectrum.ext (Ideal.comap_map_of_bijective _ g.bijective)
    right_inv := fun _ => MaximalSpectrum.ext (Ideal.map_comap_of_surjective _ g.surjective _) }

variable (m : MaximalSpectrum ↥(integralClosure A F))

theorem comap_indices :
    m.asIdeal = (indices e f h m).asIdeal.comap (normalization e f h).toRingHom :=
  (Ideal.comap_map_of_bijective _ (normalization e f h).bijective).symm

/-- Coordinate change on a discrete valuation ring of the normalization. -/
def localEquiv :
    Localization.AtPrime m.asIdeal ≃+* Localization.AtPrime (indices e f h m).asIdeal :=
  Localization.localRingEquiv _ _ (normalization e f h) (comap_indices e f h m)

theorem localEquiv_algebraMap (z : ↥(integralClosure A F)) :
    localEquiv e f h m (algebraMap (S) _ z) =
      algebraMap (T) _ (normalization e f h z) :=
  Localization.localRingHom_to_map _ _ _ (comap_indices e f h m) z

local notation "U" => Localization.AtPrime m.asIdeal
local notation "V" => Localization.AtPrime (MaximalSpectrum.asIdeal (indices e f h m))

theorem localEquiv_base (a : A) :
    localEquiv e f h m (algebraMap A (U) a) = algebraMap B (V) (e a) := by
  rw [IsScalarTower.algebraMap_apply A (S) (U), localEquiv_algebraMap,
    normalization_algebraMap, ← IsScalarTower.algebraMap_apply B (T) (V)]

variable [IsDomain A] [IsDomain B] [IsFractionRing A F] [IsFractionRing B E]

open Stacks.Normalization

theorem localEquiv_fraction :
    letI := localizationAlgebra A F m.asIdeal
    letI := localizationAlgebra B E (indices e f h m).asIdeal
    (algebraMap (V) E).comp (localEquiv e f h m).toRingHom =
      f.toRingHom.comp (algebraMap (U) F) := by
  let := localizationAlgebra A F m.asIdeal
  let := localizationAlgebra B E (indices e f h m).asIdeal
  have := isScalarTower_localization A F m.asIdeal
  have := isScalarTower_localization B E (indices e f h m).asIdeal
  apply IsLocalization.ringHom_ext m.asIdeal.primeCompl
  apply RingHom.ext
  intro z
  change algebraMap (V) E (localEquiv e f h m (algebraMap (S) (U) z)) =
    f (algebraMap (U) F (algebraMap (S) (U) z))
  rw [localEquiv_algebraMap, ← IsScalarTower.algebraMap_apply (T) (V) E,
    ← IsScalarTower.algebraMap_apply (S) (U) F]
  rfl

end ResidueEquiv

end AlgebraicGeometry.RingMilnor
