/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverLifting
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverImage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConnectedPullbacks

/-! # Factoring a morphism through its open monodromy image -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X Y Z : Scheme.{u}} {Ω : Type u} [Field Ω]

theorem pointedFundamentalGroupHom_comp_of_eq (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (e : f ≫ g = h) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    (z : Spec (.of Ω) ⟶ Z) (hf : x ≫ f = y) (hg : y ≫ g = z) (hh : x ≫ h = z) :
    (pointedFundamentalGroupHom g y z hg).comp (pointedFundamentalGroupHom f x y hf) =
      pointedFundamentalGroupHom h x z hh := by
  subst h
  exact pointedFundamentalGroupHom_comp f g x y z hf hg

variable [IsSepClosed Ω] [ConnectedSpace X] [ConnectedSpace Y]

/-- An open fundamental group image determines a finite étale factor
such that the map to this factor is surjective on fundamental groups. -/
theorem exists_factor_of_open_image (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (ho : IsOpen (Set.range (fundamentalGroupHom f x))) :
    ∃ (A : FiniteEtale Y) (_ : ConnectedSpace A.left) (m : X ⟶ A.left),
      m ≫ A.hom = f ∧ Function.Surjective (fundamentalGroupHom m x) := by
  let U : OpenSubgroup π₁ᵉᵗ(x ≫ f) := ⟨(fundamentalGroupHom f x).toMonoidHom.range, ho⟩
  obtain ⟨A, hA, b, hb, e, he⟩ :=
    exists_connectedCover_lift_fundamentalGroup_equiv_openSubgroup (x ≫ f) U
  have hs := liftedFiberPoint_stabilizer_eq_of_groupEquiv (x ≫ f) A b hb U.toSubgroup e he
  have hfixed (g : π₁ᵉᵗ(x)) : fundamentalGroupHom f x g •
      ((fiberObjEquivHom (x ≫ f) A).symm (Over.homMk b hb)) =
        (fiberObjEquivHom (x ≫ f) A).symm (Over.homMk b hb) := by
    rw [← MulAction.mem_stabilizer_iff, hs]
    exact ⟨g, rfl⟩
  obtain ⟨m, ⟨hm, hxm⟩, _⟩ := existsUnique_lift_of_fixed_point f x A b hb hfixed
  refine ⟨A, hA, m, hm, ?_⟩
  subst b
  intro a
  obtain ⟨g, hg⟩ := (e a).property
  refine ⟨g, e.injective (Subtype.ext ?_)⟩
  rw [he, ← hg, ← pointedFundamentalGroupHom_apply A.hom (x ≫ m) (x ≫ f) hb]
  exact DFunLike.congr_fun
    (pointedFundamentalGroupHom_comp_of_eq m A.hom f hm x (x ≫ m) (x ≫ f) rfl hb rfl) g

/-- Surjectivity on fundamental groups preserves connectedness of every
connected finite étale cover under pullback. -/
theorem connected_pullback_of_surjective (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (h : Function.Surjective (fundamentalGroupHom f x)) (g : Z ⟶ Y)
    [IsFinite g] [Etale g] [ConnectedSpace Z] : ConnectedSpace ↑(Limits.pullback g f) := by
  have : IsFiniteEtale g := ⟨⟩
  let A := FiniteEtale.mk g
  have : ConnectedSpace A.left := inferInstanceAs (ConnectedSpace Z)
  have hA := isConnected_of_connectedSpace_left A
  have hp := ((autHomOfCompIso_surjective_tfae (fiber (x ≫ f)) (fiber x) (pullback f)
    (pullbackFiberIso f x)).out 3 1).mpr h
  have : IsConnected ((pullback f).obj A) := hp A hA
  exact connectedSpace_left_of_isConnected ((pullback f).obj A)

end AlgebraicGeometry.FiniteEtale
