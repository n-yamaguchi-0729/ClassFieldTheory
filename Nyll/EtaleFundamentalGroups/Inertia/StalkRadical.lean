/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.SourceStalkRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteRadical
public import Nyll.EtaleFundamentalGroups.Inertia.SourcePlaceRestriction
import Nyll.GaloisCohomology.Topology.GaloisRestrictionScalars
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimensionDVRStalkIsClosed

/-! # Inertia in a morphism of curves carrying roots of local parameters -/

@[expose] public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace

namespace EtaleFundamentalGroups.Inertia

variable {X Y : Scheme.{u}}

/-- The image of some local parameter has an actual n-th root upstairs. -/
def HasParameterRoot (f : Y ⟶ X) (y : Y) (n : ℕ) : Prop :=
  ∃ t : X.presheaf.stalk (f y), Irreducible t ∧
    ∃ a : Y.presheaf.stalk y, a ^ n = f.stalkMap y t

variable [IsIntegral X] [IsIntegral Y]
    {F L : Type u} [Field F] [Field L] [Algebra F L]
    (pX : Spec (.of F) ⟶ X) [IsDominant pX] [IsPreimmersion pX]
    (pY : Spec (.of L) ⟶ Y) [IsDominant pY] [IsPreimmersion pY]
    (Ω : Type u) [Field Ω] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    [IsSepClosure F Ω] [IsSepClosure L Ω]
    (f : Y ⟶ X) (hf : pY ≫ f = Spec.algebraMap F L ≫ pX)
    {n : ℕ} {D : Type v} [Group D] [TopologicalSpace D] [DiscreteTopology D]
    (χ : Gal(Ω/F) →ₜ* D) (hχ : ∀ g, χ g ^ n = 1)

attribute [local instance] normalizationInertiaImageAction

include hf hχ in
/-- At a point carrying a root, the pullback character kills every
normalization inertia above the point, with no choice of prolongation. -/
theorem source_inertia_le_ker_of_parameter_root (y : Y)
    [IsDiscreteValuationRing (X.presheaf.stalk (f y))]
    (hn : IsUnit (n : X.presheaf.stalk (f y))) (h : HasParameterRoot f y n) :
    sourceAbsoluteStalkInertiaImage pY Ω y ≤
      (χ.toMonoidHom.comp (AlgEquiv.restrictScalarsHom F)).ker := by
  obtain ⟨t, ht, a, ha⟩ := h
  let A := X.presheaf.stalk (f y)
  let B := Y.presheaf.stalk y
  let : Algebra A F := genericFieldSourceStalkAlgebra pX (f y)
  let : Algebra B L := genericFieldSourceStalkAlgebra pY y
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing pX (f y)
  have : IsFractionRing B L := genericFieldSourceStalk_isFractionRing pY y
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  let : Algebra B Ω := ((algebraMap L Ω).comp (algebraMap B L)).toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B L Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra A B := (f.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have : IsScalarTower A B Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change algebraMap F Ω (algebraMap A F x) = algebraMap L Ω (algebraMap B L (f.stalkMap y x))
    rw [IsScalarTower.algebraMap_apply F L Ω]
    exact congrArg (algebraMap L Ω)
      (RingHom.congr_fun (genericFieldSourceStalkMap_comp pX pY f hf y) x).symm
  have ha' : (algebraMap B Ω a) ^ n = algebraMap A Ω t := by
    rw [← map_pow, ha, IsScalarTower.algebraMap_apply A B Ω]
    rfl
  change (⨆ Q : MaximalSpectrum (integralClosure B Ω), Q.asIdeal.inertia Gal(Ω/L)) ≤ _
  refine iSup_le fun Q σ hσ => ?_
  have : Q.asIdeal.IsMaximal := Q.isMaximal
  have := isMaximal_comap_normalization_of_local A B Ω Q.asIdeal
  have he := normalization_inertia_map_le_comap A B Ω F L Q.asIdeal
    (Subgroup.mem_map_of_mem _ hσ)
  exact absolute_eq_one_of_fixed_radical _ ht hn ha' χ hχ (σ.restrictScalars F) he
    (σ.commutes (algebraMap B L a))

attribute [local instance] AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

open NeronModelInfra

variable {k : Type u} [Field k] {U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U]
    [IsSepClosed Ω] [IsProper f] (j : U ⟶ X) [IsOpenImmersion j]
    (q : Spec (.of F) ⟶ U) [IsDominant q] [IsPreimmersion q]

include hχ in
/-- On an open downstairs, let the generic character be unramified.
If the missing parameters have roots upstairs, the restricted character
is unramified on the *whole* source curve. -/
theorem unramified_of_parameter_roots
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (d : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]
    (hs : pY ≫ f = Spec.algebraMap F L ≫ q ≫ j)
    (hu : (fieldSourceAbsoluteGaloisHom F Ω q).toMonoidHom.ker ≤ χ.toMonoidHom.ker)
    (hn : IsUnit (n : k))
    (hr : ∀ y : closedPoints Y, f y.val ∉ Set.range j → HasParameterRoot f y.val n) :
    (fieldSourceAbsoluteGaloisHom L Ω pY).toMonoidHom.ker ≤
      (χ.toMonoidHom.comp (AlgEquiv.restrictScalarsHom F)).ker := by
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have := Smooth.isNormalIntegral_of_isIntegral d
  have hc : Continuous (χ.toMonoidHom.comp (AlgEquiv.restrictScalarsHom F :
      Gal(Ω/L) →* Gal(Ω/F))) :=
    χ.continuous.comp (InfiniteGalois.restrictScalarsHom_continuous F L Ω)
  refine (fieldSourceAbsoluteGaloisHom_ker_le_iff pY Ω d _
    (isClosed_singleton.preimage hc)).mpr ?_
  intro y
  by_cases hy : f y.val ∈ Set.range j
  · have hm := sourceAbsoluteStalkInertiaImage_map_le (q ≫ j) pY Ω (f y.val) y.val
      (f.stalkMap y.val).hom (genericFieldSourceStalkMap_comp (q ≫ j) pY f hs y.val)
    have h' : sourceAbsoluteStalkInertiaImage (q ≫ j) Ω (f y.val) ≤ χ.toMonoidHom.ker := by
      obtain ⟨x, hx⟩ := hy
      rw [← hx]
      exact (sourceAbsoluteStalkInertiaImage_open_le_ker q Ω j x).trans hu
    exact fun σ hσ => h' (hm (Subgroup.mem_map_of_mem _ hσ))
  · have hcl : IsClosed ({f y.val} : Set X) := by
      simpa only [Set.image_singleton] using
        f.isClosedMap {y.val} (mem_closedPoints_iff.mp y.property)
    have := SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c _ hcl
    let : Algebra k (X.presheaf.stalk (f y.val)) := stalkAlgebra c _
    exact source_inertia_le_ker_of_parameter_root (q ≫ j) pY Ω f hs χ hχ y.val
      (by simpa only [map_natCast] using hn.map (algebraMap k (X.presheaf.stalk (f y.val))))
      (hr y hy)

end EtaleFundamentalGroups.Inertia
