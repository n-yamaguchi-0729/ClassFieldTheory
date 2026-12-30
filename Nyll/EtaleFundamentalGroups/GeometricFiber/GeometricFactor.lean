/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImageFactor
public import Nyll.EtaleFundamentalGroups.GeometricFiber.HomotopySequenceMaps
public import Nyll.SchemeTheory.Morphisms.GeometricFibreDescent
import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Cancellation

/-! # Separating the geometric components of a family

A finite étale diagram with geometrically integral fibres gives an open
monodromy image. Passing to the intermediate cover for that image makes
the original family geometrically integral, without changing its source.
-/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X Y Z B : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z]
    [ConnectedSpace B] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (p : X ⟶ Y) (d : X ⟶ B) (f : Y ⟶ Z) (b : B ⟶ Z) (e : d ≫ b = p ≫ f)
    (x : Spec (.of Ω) ⟶ X)

include e in
omit [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z] in
private theorem range_le_of_geometric_square [UniversallyOpen d] [GeometricallyIntegral d]
    (h : (x ≫ d) ≫ b = (x ≫ p) ≫ f) :
    (pointedFundamentalGroupHom b (x ≫ d) ((x ≫ p) ≫ f) h).toMonoidHom.range ≤
      (fundamentalGroupHom f (x ≫ p)).toMonoidHom.range := by
  have := geometricallyConnected_of_geometricallyIrreducible d
  have hs := fundamentalGroupHom_surjective_of_universallyOpen_geometricallyConnected d x
  have he := pointedFundamentalGroupHom_comp_of_eq d b (p ≫ f) e x (x ≫ d)
    ((x ≫ p) ≫ f) rfl h (Category.assoc _ _ _).symm
  rw [← pointedFundamentalGroupHom_comp p f x (x ≫ p) ((x ≫ p) ≫ f) rfl rfl] at he
  rintro _ ⟨g, rfl⟩
  obtain ⟨a, rfl⟩ := hs g
  exact ⟨fundamentalGroupHom p x a, (DFunLike.congr_fun he a).symm⟩

include e in
/-- A single geometrically integral diagram suffices. The new base is
an intermediate finite étale cover of the original base. -/
theorem exists_geometric_factor_of_square [IsFinite p] [Etale p] [IsFinite b] [Etale b]
    [UniversallyOpen d] [GeometricallyIntegral d] :
    ∃ (A : FiniteEtale Z) (_ : ConnectedSpace A.left) (m : Y ⟶ A.left),
      m ≫ A.hom = f ∧ GeometricallyIntegral m := by
  let x := X.algClosedPointHom (Classical.arbitrary X)
  have h : (x ≫ d) ≫ b = (x ≫ p) ≫ f := by rw [Category.assoc, e, Category.assoc]
  have hle := range_le_of_geometric_square p d f b e x h
  have : IsFiniteEtale b := ⟨⟩
  have ho : IsOpen (Set.range (fundamentalGroupHom f (x ≫ p))) := by
    apply Subgroup.isOpen_mono hle
    erw [pointedFundamentalGroupHom_range_eq_stabilizer (FiniteEtale.mk b) (x ≫ d) _ h]
    apply stabilizer_isOpen
  obtain ⟨A, hA, m, hm, hs⟩ := exists_factor_of_open_image f (x ≫ p) ho
  let z := (x ≫ p) ≫ m
  have hz : z ≫ A.hom = (x ≫ p) ≫ f := by unfold z; rw [Category.assoc, hm]
  let a := (fiberObjEquivHom ((x ≫ p) ≫ f) A).symm (Over.homMk z hz)
  have hfix (g : π₁ᵉᵗ(x ≫ p)) : fundamentalGroupHom f (x ≫ p) g • a = a := by
    rw [← MulAction.mem_stabilizer_iff]
    change _ ∈ MulAction.stabilizer _ ((fiberObjEquivHom _ A).symm (Over.homMk z hz))
    rw [← pointedFundamentalGroupHom_range_eq_stabilizer]
    exact ⟨fundamentalGroupHom m (x ≫ p) g, DFunLike.congr_fun
      (pointedFundamentalGroupHom_comp_of_eq m A.hom f hm (x ≫ p) z _ rfl hz rfl) g⟩
  obtain ⟨t, ⟨ht, hxt⟩, _⟩ :=
    existsUnique_pointed_lift_of_fixed_point b (x ≫ d) ((x ≫ p) ≫ f) h A z hz (by
      intro g
      obtain ⟨a, ha⟩ := hle (show pointedFundamentalGroupHom b (x ≫ d) _ h g ∈
        (pointedFundamentalGroupHom b (x ≫ d) _ h).toMonoidHom.range from ⟨g, rfl⟩)
      exact ha ▸ hfix a)
  have ht' : d ≫ t = p ≫ m := by
    have hu := existsUnique_pointed_lift_of_fixed_point (p ≫ f) x ((x ≫ p) ≫ f)
      (Category.assoc _ _ _).symm A z hz (by
        intro g
        rw [← pointedFundamentalGroupHom_comp p f x (x ≫ p) ((x ≫ p) ≫ f) rfl rfl]
        exact hfix (fundamentalGroupHom p x g))
    exact hu.unique ⟨by rw [Category.assoc, ht, e], by rw [← Category.assoc, hxt]⟩
      ⟨by rw [Category.assoc, hm], (Category.assoc _ _ _).symm⟩
  have : IsFiniteEtale A.hom := A.prop
  have : IsFinite (t ≫ A.hom) := ht.symm ▸ ‹IsFinite b›
  have : IsFinite t := IsFinite.of_comp t A.hom
  have : Etale t := etale_of_etale_over t ht
  have : Surjective t :=
    ⟨Set.range_eq_univ.mp <| IsClopen.eq_univ
      ⟨t.isClosedMap.isClosed_range, t.isOpenMap.isOpen_range⟩ (Set.range_nonempty _)⟩
  have := connected_pullback_of_surjective m (x ≫ p) hs t
  exact ⟨A, hA, m, hm, GeometricallyIntegral.of_finiteEtale_square m t p d ht'⟩

end AlgebraicGeometry.FiniteEtale
