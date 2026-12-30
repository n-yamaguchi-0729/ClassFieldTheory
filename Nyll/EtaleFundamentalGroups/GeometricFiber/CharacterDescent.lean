/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Nyll.EtaleFundamentalGroups.ContinuousActions.RestrictionEssentialImage
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalUniverse
import Nyll.EtaleFundamentalGroups.GaloisCategories.PointStabilizerMorphism
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Mathlib.CategoryTheory.EssentialImage

/-! # Finite covers detecting descent of discrete representations -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)

/-- For a surjective map on fundamental groups a finite étale cover
descends exactly when its monodromy kills the kernel. -/
theorem pullback_essImage_iff_ker_le_ker_ρAut (j : X ⟶ Y)
    (hj : Function.Surjective (fundamentalGroupHom j z)) (W : FiniteEtale X) :
    (pullback j).essImage W ↔ (fundamentalGroupHom j z).toMonoidHom.ker ≤
      (Action.ρAut (((functorToContAction (fiber z)).obj W).obj)).ker := by
  let F := functorToContAction (fiber z)
  have h : (pullback j ⋙ F).essImage (F.obj W) ↔
      (fundamentalGroupHom j z).toMonoidHom.ker ≤ (Action.ρAut (F.obj W).obj).ker := by
    rw [Functor.essImage_eq_of_natIso (pullbackContActionIso j z)]
    rw [Functor.essImage_comp_apply_of_essSurj]
    exact ContAction.essImage_res_iff_ker_le_ker_ρAut (fundamentalGroupHom j z) hj _
  rw [← h]
  constructor
  · rintro ⟨V, ⟨e⟩⟩
    exact ⟨V, ⟨F.mapIso e⟩⟩
  · rintro ⟨V, ⟨e⟩⟩
    exact ⟨V, ⟨F.preimageIso e⟩⟩

variable {A : Type*} [Group A] [TopologicalSpace A] [DiscreteTopology A]

/-- One finite étale Galois cover detects descent of a discrete
representation simultaneously along every surjection on fundamental groups. -/
theorem exists_cover_detecting_character_descent (χ : π₁ᵉᵗ(z) →ₜ* A) :
    ∃ W : FiniteEtale X, IsGalois W ∧
      ∀ {T : Scheme.{u}} [ConnectedSpace T] (j : X ⟶ T),
        Function.Surjective (fundamentalGroupHom j z) →
        ((pullback j).essImage W ↔
          (fundamentalGroupHom j z).toMonoidHom.ker ≤ χ.toMonoidHom.ker) := by
  let F := fiber z
  let U := ProCGroups.ProC.OpenNormalSubgroup.ker χ
  obtain ⟨W, hW, w, hw⟩ := exists_galois_object_point_stabilizer_eq_any_universe F U
  refine ⟨W, hW, ?_⟩
  intro T _ j hj
  rw [pullback_essImage_iff_ker_le_ker_ρAut z j hj]
  have hker : (Action.ρAut (((functorToContAction F).obj W).obj)).ker =
      χ.toMonoidHom.ker := by
    ext g
    rw [MonoidHom.mem_ker]
    constructor
    · intro hg
      change g ∈ (U : Subgroup (Aut F))
      rw [← hw]
      exact congrArg (fun a : Aut (F.obj W) ↦ a.asIso.hom w) hg
    · intro hg
      apply Aut.ext
      apply Iso.ext
      apply FintypeCat.hom_ext
      intro v
      let v' : F.obj W := v
      change g ∈ MulAction.stabilizer (Aut F) v'
      rw [← stabilizer_eq_of_isGalois F W w v', hw]
      exact hg
  rw [hker]

end AlgebraicGeometry.FiniteEtale
