/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.LocalNormalizationInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.SuppliedSourceNormalKernel
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces

/-! # Restriction of supplied stalk inertia along a local map -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace

namespace EtaleFundamentalGroups.Inertia

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {F L : Type u} [Field F] [Field L] [Algebra F L]
    (pX : Spec (.of F) ⟶ X) [IsDominant pX] [IsPreimmersion pX]
    (pY : Spec (.of L) ⟶ Y) [IsDominant pY] [IsPreimmersion pY]
    (Ω : Type u) [Field Ω] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    [IsSepClosure F Ω] [IsSepClosure L Ω]

attribute [local instance] normalizationInertiaImageAction

/-- Along a compatible local map at two points, restriction of scalars
carries every supplied stalk inertia subgroup into the corresponding
subgroup downstairs. -/
theorem sourceAbsoluteStalkInertiaImage_map_le
    (x : X) (y : Y) (f : X.presheaf.stalk x →+* Y.presheaf.stalk y) [IsLocalHom f]
    (h : let _ : Algebra (X.presheaf.stalk x) F := genericFieldSourceStalkAlgebra pX x
         let _ : Algebra (Y.presheaf.stalk y) L := genericFieldSourceStalkAlgebra pY y
         (algebraMap (Y.presheaf.stalk y) L).comp f =
           (algebraMap F L).comp (algebraMap (X.presheaf.stalk x) F)) :
    (sourceAbsoluteStalkInertiaImage pY Ω y).map (AlgEquiv.restrictScalarsHom F) ≤
      sourceAbsoluteStalkInertiaImage pX Ω x := by
  let A := X.presheaf.stalk x
  let B := Y.presheaf.stalk y
  let : Algebra A F := genericFieldSourceStalkAlgebra pX x
  let : Algebra B L := genericFieldSourceStalkAlgebra pY y
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing pX x
  have : IsFractionRing B L := genericFieldSourceStalk_isFractionRing pY y
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  let : Algebra B Ω := ((algebraMap L Ω).comp (algebraMap B L)).toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B L Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra A B := f.toAlgebra
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom f)
  have : IsScalarTower A B Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change algebraMap F Ω (algebraMap A F a) = algebraMap L Ω (algebraMap B L (f a))
    rw [IsScalarTower.algebraMap_apply F L Ω]
    exact congrArg (algebraMap L Ω) (RingHom.congr_fun h a).symm
  change (⨆ Q : MaximalSpectrum (integralClosure B Ω), Q.asIdeal.inertia Gal(Ω/L)).map
    (AlgEquiv.restrictScalarsHom F) ≤
      ⨆ Q : MaximalSpectrum (integralClosure A Ω), Q.asIdeal.inertia Gal(Ω/F)
  rw [Subgroup.map_iSup]
  apply iSup_le
  intro Q
  have : Q.asIdeal.IsMaximal := Q.isMaximal
  exact (normalization_inertia_map_le_comap A B Ω F L Q.asIdeal).trans
    (le_iSup (fun P : MaximalSpectrum (integralClosure A Ω) ↦ P.asIdeal.inertia Gal(Ω/F))
      ⟨_, isMaximal_comap_normalization_of_local A B Ω Q.asIdeal⟩)

attribute [local instance] AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

/-- At a point of an open curve, the normalization inertia computed on
the compactification is already killed on the open curve. -/
theorem sourceAbsoluteStalkInertiaImage_open_le_ker [IsNormalIntegral X]
    [IsSepClosed Ω] (j : X ⟶ Y) [IsOpenImmersion j] (x : X) :
    sourceAbsoluteStalkInertiaImage (pX ≫ j) Ω (j x) ≤
      (fieldSourceAbsoluteGaloisHom F Ω pX).toMonoidHom.ker := by
  have : IsIso (j.stalkMap x) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := j)).mp inferInstance).2 x
  let e := (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv
  let A := X.presheaf.stalk x
  let B := Y.presheaf.stalk (j x)
  let : Algebra A F := genericFieldSourceStalkAlgebra pX x
  let : Algebra B F := genericFieldSourceStalkAlgebra (pX ≫ j) (j x)
  have : IsLocalHom e.symm.toRingHom := isLocalHom_toRingHom e.symm
  have h : (algebraMap B F).comp e.symm.toRingHom =
      (algebraMap F F).comp (algebraMap A F) := by
    apply RingHom.ext
    intro a
    have h' : algebraMap A F (e (e.symm a)) = algebraMap B F (e.symm a) :=
      RingHom.congr_fun (genericFieldSourceStalkMap_open j pX x) (e.symm a)
    rw [e.apply_symm_apply] at h'
    exact h'.symm
  have hs := sourceAbsoluteStalkInertiaImage_map_le pX (pX ≫ j) Ω x (j x)
    e.symm.toRingHom h
  refine le_trans ?_ (sourceAbsoluteStalkInertiaImage_le_ker pX Ω x)
  intro g hg
  exact hs ⟨g, hg, rfl⟩

end EtaleFundamentalGroups.Inertia
