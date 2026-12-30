/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.DivisorTest
public import Nyll.SchemeTheory.Nisnevich.ExcisionRestriction

/-! # Point classes detected on an étale test

A chart with excision on a neighbourhood of a point detects the
vanishing of a local class even if its restriction vanishes only
after a further shrinking about the distinguished lift. -/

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

theorem pointClass_zero_of_excision (h : x ∈ U)
    (c : PointExcision (schemeMap P) x y) (g : P ⟶ testObj U)
    (a : ClosureH F x U n)
    (ha : resSupport F (testMap (inf_le_left : U ⊓ awayPoint x ≤ U)) g n a = 0) :
    pointClass F x h n a = 0 := by
  obtain ⟨B, hb, hu⟩ := c.neighbourhood
  let V := U ⊓ B
  have i : V ≤ U := inf_le_left
  let f := testMap (inf_le_left : U ⊓ awayPoint x ≤ U)
  have hg : UniqueFieldLifts g.left (Set.range (testMap i).left ∩ (Set.range f.left)ᶜ) := by
    have he : g.left ≫ U.ι = schemeMap P := MorphismProperty.Over.w g
    rw [← he] at hu
    apply (UniqueFieldLifts.of_comp U.ι hu).mono
    rintro t ⟨ht, hn⟩
    have ht' := (mem_range_testMap i t).mp ht
    refine ⟨ht'.2, ?_⟩
    by_contra hz
    exact hn ((mem_range_testMap _ t).mpr ⟨ht'.1, hz⟩)
  refine (pointClass_eq_zero_iff h a).mpr ⟨V, ⟨h, hb⟩, i, ?_⟩
  exact supportMap_zero_of_resSupport (testMap inf_le_left) f
    (testMap (inf_le_inf_right (awayPoint x) i)) (testMap i) (testObj_hom_ext _ _) a
    (resSupport_zero_of_excision f (testMap i) g hg a ha)

/-- Restrict the pair of a test and the complement of a point closure. -/
def testClosureRes (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (P : X.Etale) (y : P.left) (D : P.left.Opens) (n : ℕ) :
    supported (openInclusion P (awayPoint y)) F n →+
      supported (inside (U := P) (inf_le_left : D ⊓ awayPoint y ≤ D)) F n :=
  supportMap F (inside inf_le_left) (openInclusion P (awayPoint y)) (inside inf_le_right)
    (openInclusion P D) (by rw [inside_inclusion, inside_inclusion]) n

theorem testClosureRes_boundary (D : P.left.Opens)
    (s : F.obj.obj (op (openTest P (awayPoint y)))) :
    testClosureRes F P y D 1 (supportSectionBoundary F (openInclusion P (awayPoint y)) s) =
      supportSectionBoundary F (inside (U := P) (inf_le_left : D ⊓ awayPoint y ≤ D))
        (F.obj.map (inside (U := P) (inf_le_right : D ⊓ awayPoint y ≤ awayPoint y)).op s) :=
  (supportSectionBoundary_natural (inside inf_le_left) (openInclusion P (awayPoint y))
    (inside inf_le_right) (openInclusion P D)
    (by rw [inside_inclusion, inside_inclusion]) s).symm

theorem pointClass_zero_of_test (h : x ∈ U)
    (c : PointExcision (schemeMap P) x y) (g : P ⟶ testObj U)
    (a : ClosureH F x U n) (D : P.left.Opens) (hy : y ∈ D)
    (ha : testClosureRes F P y D n (onClosure F c g n a) = 0) :
    pointClass F x h n a = 0 := by
  let f := testMap (inf_le_left : U ⊓ awayPoint x ≤ U)
  let k := openInclusion P D
  let j := inside (U := P) (inf_le_left : D ⊓ awayPoint y ≤ D)
  let i := inside (U := P) (inf_le_right : D ⊓ awayPoint y ≤ awayPoint y)
  let l := toOpen P (c.outside g)
  have he : i ≫ openInclusion P (awayPoint y) = j ≫ k := by
    rw [inside_inclusion, inside_inclusion]
  have ht : supportMap F j f (i ≫ l) (k ≫ g) (testObj_hom_ext _ _) n a = 0 :=
    (supportMap_comp_of_eq j (openInclusion P (awayPoint y)) f i k he l g
      (testObj_hom_ext _ _) (i ≫ l) (k ≫ g) (testObj_hom_ext _ _) rfl a).symm.trans ha
  apply pointClass_zero_of_excision h (P := openTest P D) (c.shrink D hy) (k ≫ g) a
  refine resSupport_zero_of_supportMap j f (i ≫ l) (k ≫ g) (testObj_hom_ext _ _) ?_ a ht
  intro t ht
  have h' := (mem_range_testMap _ _).mp ht
  have hg : D.ι ≫ g.left ≫ U.ι = D.ι ≫ schemeMap P := by
    rw [show g.left ≫ U.ι = schemeMap P from MorphismProperty.Over.w g]
  have hs : D.ι t ∈ (schemeMap P) ⁻¹ᵁ awayPoint x := by
    change schemeMap P (D.ι t) ∈ awayPoint x
    exact (congrArg (fun u : D.toScheme ⟶ X => u t) hg) ▸ h'.2
  rw [c.preimage] at hs
  exact (mem_range_testMap (X := P.left) (inf_le_left : D ⊓ awayPoint y ≤ D) t).mpr
    ⟨t.property, hs⟩

end AlgebraicGeometry.Scheme.Nisnevich
