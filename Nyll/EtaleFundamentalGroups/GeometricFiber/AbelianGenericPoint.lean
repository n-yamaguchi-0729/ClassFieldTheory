/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianRetraction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective

/-! # Testing an abelianized map at a dominant point -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {S X Y C : Scheme.{u}} [ConnectedSpace S] [IsIntegral X] [ConnectedSpace Y]
    [ConnectedSpace C] {K L Ω : Type u} [Field K] [Field L] [Field Ω]
    [IsSepClosed K] [IsSepClosed L] [IsSepClosed Ω]
    (a : Spec (.of K) ⟶ S) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of L) ⟶ Y)

local notation "π" => abelianFundamentalGroupHom

/-- A dense preimmersion into a normal integral scheme gives a surjection
also on abelianized groups and with unrelated choices of base point. -/
theorem abelianFundamentalGroupHom_surjective_of_preimmersion [IsNormalIntegral X]
    (j : S ⟶ X) [IsPreimmersion j] [IsDominant j] [QuasiCompact j] :
    Function.Surjective (π a j x) :=
  (abelianBasePoint (a ≫ j) x).surjective.comp
    (TopologicalAbelianization.surjective_map_of_surjective _
      (fundamentalGroupHom_surjective_of_isPreimmersion_of_isDominant j a))

/-- Two sections of a morphism which is injective on abelianized groups
give the same maps after composition with any morphism. -/
theorem abelianFundamentalGroupHom_eq_of_sections (c : Spec (.of K) ⟶ C)
    (p : C ⟶ S) (hi : Function.Injective (π c p a))
    (u v : S ⟶ C) (hu : u ≫ p = 𝟙 S) (hv : v ≫ p = 𝟙 S) (m : C ⟶ X) :
    π a (u ≫ m) x = π a (v ≫ m) x := by
  have he : π a u c = π a v c := by
    apply ContinuousMonoidHom.ext
    intro g
    exact hi (((abelianFundamentalGroupHom_leftInverse a u c p hu) g).trans
      ((abelianFundamentalGroupHom_leftInverse a v c p hv) g).symm)
  rw [← abelianFundamentalGroupHom_comp a u c, ← abelianFundamentalGroupHom_comp a v c, he]

/-- A retraction which induces the identity on a dense preimmersion at
the level of abelianized fundamental groups already gives a bijection. -/
theorem abelianFundamentalGroupHom_bijective_of_generic [IsNormalIntegral X]
    (j : S ⟶ X) [IsPreimmersion j] [IsDominant j] [QuasiCompact j]
    (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y)
    (he : π a j x = π a (j ≫ f ≫ s) x) :
    Function.Bijective (π x f y) := by
  refine ⟨Function.LeftInverse.injective (g := π y s x) ?_,
    (abelianFundamentalGroupHom_leftInverse y s x f hs).surjective⟩
  intro b
  obtain ⟨g, rfl⟩ := abelianFundamentalGroupHom_surjective_of_preimmersion a x j b
  have h : ((π y s x).comp (π x f y)).comp (π a j x) = π a j x := by
    rw [abelianFundamentalGroupHom_comp, abelianFundamentalGroupHom_comp, ← he]
  exact DFunLike.congr_fun h g

end AlgebraicGeometry.FiniteEtale
