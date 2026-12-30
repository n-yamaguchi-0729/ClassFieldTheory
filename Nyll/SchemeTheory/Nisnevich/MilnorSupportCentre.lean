/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportTestOpen
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportFieldLifts
public import Nyll.SchemeTheory.Nisnevich.ClosedSum
public import Nyll.SchemeTheory.Nisnevich.SupportRestriction

/-! # Excision from finite sets of closed points to a pointed test object -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V : X.Etale}
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

variable {x z : closedPoints X} {y : U.left} {A : U.left.Opens}
    {S T : Finset (closedPoints X)} {n : ℕ}

/-- A lifted point of a test object with the excision property over the given closed point. -/
structure Centre (U : X.Etale) (x : closedPoints X) (y : U.left) : Prop where
  /-- The point lies over the specified closed point. -/
  over : U.hom y = x.val
  /-- Every field point supported there lifts uniquely. -/
  unique : UniqueFieldLifts U.hom {x.val}

theorem Centre.fibre (h : Centre U x y) : U.hom ⁻¹' ({x.val} : Set X) = {y} :=
  preimage_singleton_of_unique U.hom h.over h.unique

theorem Centre.closed (h : Centre U x y) : IsClosed ({y} : Set U.left) :=
  h.fibre ▸ (mem_closedPoints_iff.mp x.property).preimage U.hom.continuous

theorem Centre.residue_bijective (h : Centre U x y) :
    Function.Bijective (U.hom.residueFieldMap y).hom :=
  residue_bijective_of_unique U.hom h.over h.unique

theorem Centre.outside (h : Centre U x y) :
    awayPoint y ≤ U.hom ⁻¹ᵁ punctured {x} := by
  intro z hz
  change U.hom z ∈ punctured {x}
  rw [mem_punctured]
  intro w hw he
  rw [Finset.mem_singleton.mp hw] at he
  have : z ∈ U.hom ⁻¹' ({x.val} : Set X) := he.symm
  rw [h.fibre, Set.mem_singleton_iff] at this
  exact (mem_awayPoint _ _).mp hz (this.symm ▸ specializes_refl y)

theorem Centre.preimage (h : Centre U x y) :
    U.hom ⁻¹ᵁ punctured {x} ≤ awayPoint y := by
  intro z hz
  apply (mem_awayPoint _ _).mpr
  intro he
  obtain rfl := Set.mem_singleton_iff.mp (h.closed.closure_subset he.mem_closure)
  exact (mem_punctured _ _).mp hz x (Finset.mem_singleton_self x) h.over.symm

theorem Centre.top_unique (h : Centre U x y) :
    UniqueFieldLifts (toTop U).left
      (Set.range (testMap (le_top : punctured {x} ≤ ⊤)).left)ᶜ := by
  let i := (⊤ : X.Opens).ι
  have hi : (toTop U).left ≫ i = U.hom := MorphismProperty.Over.w (toTop U)
  intro L _ p hp
  have hr : Set.range (p ≫ i) ⊆ {x.val} := by
    rintro _ ⟨z, rfl⟩
    by_contra he
    apply hp ⟨z, rfl⟩
    rw [mem_range_testMap, mem_punctured]
    intro w hw
    obtain rfl := Finset.mem_singleton.mp hw
    exact fun h' => he h'.symm
  obtain ⟨q, hq, hu⟩ := h.unique (p ≫ i) hr
  have : Mono i := inferInstanceAs (Mono (⊤ : X.Opens).ι)
  refine ⟨q, (cancel_mono i).mp ?_, fun r e => hu r ?_⟩
  · rw [Category.assoc, hi, hq]
  · change r ≫ U.hom = p ≫ i
    change r ≫ (toTop U).left = p at e
    rw [← hi, ← Category.assoc, e]

/-- Restriction of a finite support to a punctured test pair. -/
def onFinite (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (U : X.Etale)
    {A : U.left.Opens} (h : A ≤ U.hom ⁻¹ᵁ punctured S) (n : ℕ) :
    FiniteSupportH G S n →+ supported (openInclusion U A) G n :=
  supportMap G (openInclusion U A) (testMap le_top) (toOpen U h) (toTop U)
    (toOpen_top U h) n

theorem Centre.onFinite_bijective (h : Centre U x y)
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    Function.Bijective (onFinite G U h.outside n) := by
  apply supportMap_bijective_of_excision _ _ _ _ _ _ h.top_unique
  intro t ht
  rw [range_openInclusion]
  apply h.preimage
  rw [mem_range_testMap] at ht
  have e : (⊤ : X.Opens).ι ((toTop U).left t) = U.hom t :=
    congrArg (fun f : U.left ⟶ X => f t) (MorphismProperty.Over.w (toTop U))
  rwa [e] at ht

theorem onFinite_enlarge (h : A ≤ U.hom ⁻¹ᵁ punctured S) (i : T ⊆ S)
    (k : A ≤ U.hom ⁻¹ᵁ punctured T) (a : FiniteSupportH G T n) :
    onFinite G U h n (enlargeSupport G i n a) = onFinite G U k n a :=
  supportMap_comp_of_eq _ _ _ _ _ (toOpen_top U h) _ _ _ _ _ (toOpen_top U k)
    ((terminal_open X).hom_ext _ _) a

theorem onFinite_boundary (h : A ≤ U.hom ⁻¹ᵁ punctured S)
    (s : G.obj.obj (op (testObj (punctured S)))) :
    onFinite G U h 1 (relSectionBoundary G (le_top : punctured S ≤ ⊤) s) =
      supportSectionBoundary G (openInclusion U A) (G.obj.map (toOpen U h).op s) :=
  (supportSectionBoundary_natural _ _ _ _ (toOpen_top U h) s).symm

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
