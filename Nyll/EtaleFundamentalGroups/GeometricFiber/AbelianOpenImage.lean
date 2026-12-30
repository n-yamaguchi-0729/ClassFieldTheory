/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianDomination
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianComposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
public import Nyll.ProCGroups.Abelian.OpenRange
public import Nyll.SchemeTheory.Morphisms.FiniteEtaleMultisection

/-! # Open images of étale morphisms on abelianized fundamental groups -/

public section

universe u

open CategoryTheory ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

variable {X Y S : Scheme.{u}} [ConnectedSpace Y]
    {Ω L K : Type u} [Field Ω] [Field L] [Field K]
    [IsSepClosed Ω] [IsSepClosed L] [IsSepClosed K]
    (y : Spec (.of L) ⟶ Y) (s : Spec (.of K) ⟶ S) (x : Spec (.of Ω) ⟶ X)

local notation "π" => abelianFundamentalGroupHom

theorem isOpen_abelian_range_comp [ConnectedSpace X] (i : S ⟶ Y) (j : Y ⟶ X)
    (hi : IsOpen (Set.range (π s i y))) (hj : IsOpen (Set.range (π y j x))) :
    IsOpen (Set.range (π s (i ≫ j) x)) := by
  rw [← abelianFundamentalGroupHom_comp s i y j x]
  exact isOpen_range_comp _ _ hi hj

theorem isOpen_abelian_range_of_comp [ConnectedSpace X] (i : S ⟶ Y) (j : Y ⟶ X)
    (h : IsOpen (Set.range (π s (i ≫ j) x))) :
    IsOpen (Set.range (π y j x)) := by
  rw [← abelianFundamentalGroupHom_comp s i y j x] at h
  exact Subgroup.isOpen_mono (H₁ := ((π y j x).comp (π s i y)).toMonoidHom.range)
    (H₂ := (π y j x).toMonoidHom.range) (by rintro _ ⟨a, rfl⟩; exact ⟨π s i y a, rfl⟩) h

theorem isOpen_abelian_range_of_finite_ker [ConnectedSpace X] (i : S ⟶ Y) (j : Y ⟶ X)
    (hk : Finite (π y j x).toMonoidHom.ker)
    (ho : IsOpen (Set.range (π s (i ≫ j) x))) : IsOpen (Set.range (π s i y)) := by
  apply isOpen_range_of_comp _ _ hk
  rwa [abelianFundamentalGroupHom_comp]

variable [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]

theorem isOpen_abelian_range_immersion (i : Y ⟶ X) [IsOpenImmersion i] :
    IsOpen (Set.range (π y i x)) := by
  have hs : Function.Surjective (π y i x) :=
    (abelianBasePoint (y ≫ i) x).surjective.comp
      (TopologicalAbelianization.surjective_map_of_surjective _
        (fundamentalGroupHom_surjective_of_isOpenImmersion i y))
  rw [Set.range_eq_univ.mpr hs]
  exact isOpen_univ

omit [ConnectedSpace Y] in
/-- The morphism need not be surjective or finite. -/
theorem isOpen_abelian_range_etale [IsIntegral Y] (i : Y ⟶ X) [Etale i] [QuasiCompact i] :
    IsOpen (Set.range (π y i x)) := by
  obtain ⟨U, hd, _, _, _⟩ := exists_dense_open_finite_etale_surjective i
  have : Nonempty U.toScheme := hd.nonempty.to_subtype
  have := isIntegral_of_isOpenImmersion U.ι
  have : IsFiniteEtale (i ∣_ U) := ⟨⟩
  let a := ((i ⁻¹ᵁ U).toScheme.algClosedPoint (Classical.arbitrary _)).hom
  let b := a ≫ (i ∣_ U)
  apply isOpen_abelian_range_of_comp y a x (i ⁻¹ᵁ U).ι i
  rw [← morphismRestrict_ι]
  exact isOpen_abelian_range_comp b a x _ _ (isOpen_abelianFundamentalGroupHom_range b _ a)
    (isOpen_abelian_range_immersion b x U.ι)

end AlgebraicGeometry.FiniteEtale
