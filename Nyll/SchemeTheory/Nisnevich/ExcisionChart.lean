/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SpreadSection
public import Nyll.SchemeTheory.Nisnevich.LocalVanishing
public import Mathlib.AlgebraicGeometry.FunctionField

import Mathlib.AlgebraicGeometry.SpreadingOut
import StacksFrontier.AlgebraicGeometry.CoherentPushforwardCriteria.ClosureSubscheme

/-! # Excision charts at the generic point of a support

A positive-degree class is zero on an affine étale neighbourhood
which, after shrinking around the chosen point, is an excision
neighbourhood over an open neighbourhood in the reduced closure. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

private theorem spread_uniqueFieldLifts {A B Z : Scheme.{u}} [IsIntegral Z]
    (i : Z ⟶ A) [IsClosedImmersion i] (f : B ⟶ A) [Etale f]
    (p : Spec (.of Z.functionField) ⟶ B)
    (hp : p ≫ f = Z.fromSpecStalk (genericPoint Z) ≫ i) :
    ∃ (y : B) (D : B.Opens), f y = i (genericPoint Z) ∧ y ∈ D ∧
      ∀ D' : B.Opens, y ∈ D' → D' ≤ D → ∃ V : A.Opens, i (genericPoint Z) ∈ V ∧
        UniqueFieldLifts (D'.ι ≫ f) ((V : Set A) ∩ Set.range i) := by
  obtain ⟨U, hu, s, _, hs⟩ := spread_out_of_isGermInjective' i f p hp
  obtain ⟨D, hD, h⟩ := exists_uniqueFieldLifts_of_section f i U s hs
  let z : U.toScheme := ⟨genericPoint Z, hu⟩
  refine ⟨s z, D, congrArg (fun l : U.toScheme ⟶ A => l z) hs, hD ⟨z, rfl⟩,
    fun D' hz hd => ?_⟩
  have ho : IsOpen (U.ι '' (s ⁻¹' (D' : Set B))) :=
    U.ι.isOpenEmbedding.isOpenMap _ (D'.isOpen.preimage s.continuous)
  obtain ⟨V, hv, he⟩ := i.isClosedEmbedding.isInducing.image_eq_isOpen_inter_range ho
  refine ⟨⟨V, hv⟩, ?_, (h D' hd).mono ?_⟩
  · have hm : i (genericPoint Z) ∈ V ∩ Set.range i := by
      rw [← he]
      exact ⟨U.ι z, ⟨z, hz, rfl⟩, rfl⟩
    exact hm.1
  · change V ∩ Set.range i ⊆ _
    rw [← he]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩

variable {X : Scheme.{u}} {U V W : X.Etale}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

theorem cohomology_locally_zero_affine {K : Type u} [Field K]
    (x : Spec (.of K) ⟶ U.left) (n : ℕ) (a : cohomology U F (n + 1)) :
    ∃ (V : X.Etale) (_ : IsAffine V.left) (g : V ⟶ U) (y : Spec (.of K) ⟶ V.left),
      y ≫ g.left = x ∧ res F g (n + 1) a = 0 := by
  obtain ⟨T, j, p, hp, hj⟩ := cohomology_locally_zero x n a
  let z := IsLocalRing.closedPoint (CommRingCat.of K)
  obtain ⟨D, hD, hz, _⟩ := exists_isAffineOpen_mem_and_subset
    (show p z ∈ (⊤ : T.left.Opens) from trivial)
  have h : Set.range p ⊆ Set.range D.ι := by
    rw [Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w z]
    exact hz
  let V := Scheme.Etale.mk (D.ι ≫ T.hom)
  let q : V ⟶ T := MorphismProperty.Over.homMk D.ι rfl
  refine ⟨V, hD, q ≫ j, IsOpenImmersion.lift D.ι p h, ?_, ?_⟩
  · change IsOpenImmersion.lift D.ι p h ≫ D.ι ≫ j.left = x
    rw [← Category.assoc, IsOpenImmersion.lift_fac, hp]
  · rw [← res_comp, hj, map_zero]

/-- An affine étale neighbourhood which kills a class and on which the
excision condition persists near the given point after arbitrary further
shrinkings retaining the lift. -/
theorem cohomology_excision_chart (x : U.left) (n : ℕ) (a : cohomology U F (n + 1)) :
    ∃ (W : X.Etale) (_ : IsAffine W.left) (f : W ⟶ U) (y : W.left) (D : W.left.Opens),
      f.left y = x ∧ y ∈ D ∧ res F f (n + 1) a = 0 ∧
      ∀ D' : W.left.Opens, y ∈ D' → D' ≤ D → ∃ B : U.left.Opens, x ∈ B ∧
        UniqueFieldLifts (D'.ι ≫ f.left) ((B : Set U.left) ∩ closure {x}) := by
  let I := IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure ({x} : Set U.left))
  let Z := I.subscheme
  let i := I.subschemeι
  have : IsIntegral Z := IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure x
  have he : i (genericPoint Z) = x :=
    IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure x
  have hr : Set.range i = closure {x} :=
    I.range_subschemeι.trans (IdealSheafData.coe_support_vanishingIdeal _)
  let p : Spec (.of Z.functionField) ⟶ U.left := Z.fromSpecStalk (genericPoint Z) ≫ i
  obtain ⟨W, ha, f, q, hq, hf⟩ := cohomology_locally_zero_affine p n a
  obtain ⟨y, D, hy, hd, h⟩ := spread_uniqueFieldLifts i f.left q hq
  refine ⟨W, ha, f, y, D, hy.trans he, hd, hf, fun D' hy' hD' => ?_⟩
  obtain ⟨B, hb, hB⟩ := h D' hy' hD'
  exact ⟨B, he ▸ hb, (hr ▸ hB)⟩

end AlgebraicGeometry.Scheme.Nisnevich
