/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PointExcision
public import Nyll.SchemeTheory.Nisnevich.DivisorGenericValue
public import Nyll.SchemeTheory.Nisnevich.ExcisionChart

/-! # Étale tests for cohomology near a point

Given a class in positive degree on an open neighbourhood, we choose
a test which kills the class and simultaneously satisfies excision on
an open part of the point closure. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open MilnorSupport

variable {X : Scheme.{u}} {U V : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {x : X}

local notation "η" => genericPoint X

variable {P : X.Etale} {y : P.left} {n : ℕ}

theorem PointExcision.post_open {Y Z : Scheme.{u}} {f : Y ⟶ X} {z : Y}
    (h : PointExcision f x z) (j : X ⟶ Z) [IsOpenImmersion j] :
    PointExcision (f ≫ j) (j x) z := by
  obtain ⟨D, hx, hd⟩ := h.neighbourhood
  let B : Z.Opens := ⟨_, j.isOpenEmbedding.isOpenMap _ D.isOpen⟩
  refine ⟨congrArg j h.over, B, ⟨x, hx, rfl⟩, (hd.post_open j).mono ?_⟩
  rintro _ ⟨⟨t, ht, rfl⟩, h'⟩
  refine ⟨t, ⟨ht, ?_⟩, rfl⟩
  rw [j.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
  exact h'

theorem exists_pointExcision [IsLocallyNoetherian X] [IsNormal X] (h : x ∈ U)
    (a : OpenH F U (n + 1)) :
    ∃ (P : X.Etale) (_ : IsIntegral P.left) (_ : NoetherianSpace P.left)
      (g : P ⟶ testObj U) (y : P.left),
      PointExcision (schemeMap P) x y ∧ res F g (n + 1) a = 0 := by
  let z : (testObj U).left := ⟨x, h⟩
  obtain ⟨W, _, f, w, D, hw, hd, ha, hs⟩ :=
    cohomology_excision_chart z n a
  obtain ⟨E, he, hE, hI⟩ := exists_integral_open (schemeMap W) hd
  obtain ⟨B, hb, hB⟩ := hs E he hE
  let P := openTest W E
  let g : P ⟶ testObj U := openInclusion W E ≫ f
  let y : P.left := ⟨w, he⟩
  have : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian (schemeMap W)
  have : IsNoetherian W.left := {}
  have hn : NoetherianSpace P.left := E.ι.isOpenEmbedding.isInducing.noetherianSpace
  have hc : PointExcision g.left z y := ⟨hw, B, hb, hB⟩
  have hg : g.left ≫ U.ι = schemeMap P := MorphismProperty.Over.w g
  refine ⟨P, hI, hn, g, y, ?_, ?_⟩
  · exact hg ▸ hc.post_open U.ι
  · rw [show g = openInclusion W E ≫ f from rfl, ← res_comp, ha, map_zero]

theorem PointExcision.outside (c : PointExcision (schemeMap P) x y) (g : P ⟶ testObj U) :
    awayPoint y ≤ P.hom ⁻¹ᵁ (U ⊓ awayPoint x) := by
  intro z hz
  refine ⟨?_, ?_⟩
  · have h : g.left ≫ U.ι = schemeMap P := MorphismProperty.Over.w g
    change schemeMap P z ∈ U
    rw [← h]
    exact (g.left z).property
  · change z ∈ (schemeMap P) ⁻¹ᵁ awayPoint x
    rw [c.preimage]
    exact hz

/-- Restrict a class supported on a point closure to a lifted point closure. -/
def onClosure (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (c : PointExcision (schemeMap P) x y) (g : P ⟶ testObj U) (n : ℕ) :
    ClosureH F x U n →+ supported (openInclusion P (awayPoint y)) F n :=
  supportMap F (openInclusion P (awayPoint y)) (testMap inf_le_left)
    (toOpen P (c.outside g)) g (testObj_hom_ext _ _) n

theorem onClosure_boundary (c : PointExcision (schemeMap P) x y) (g : P ⟶ testObj U)
    (s : F.obj.obj (op (testObj (U ⊓ awayPoint x)))) :
    onClosure F c g 1 (closureSectionBoundary F x U s) =
      supportSectionBoundary F (openInclusion P (awayPoint y))
        (F.obj.map (toOpen P (c.outside g)).op s) :=
  (supportSectionBoundary_natural (openInclusion P (awayPoint y)) (testMap inf_le_left)
    (toOpen P (c.outside g)) g (testObj_hom_ext _ _) s).symm

end AlgebraicGeometry.Scheme.Nisnevich
