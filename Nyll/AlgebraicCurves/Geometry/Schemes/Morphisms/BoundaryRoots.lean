/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.SectionParameter
public import Nyll.SchemeTheory.Morphisms.SplitBoundary
public import Nyll.SchemeTheory.Morphisms.EtaleSectionRoot
public import Nyll.SchemeTheory.Morphisms.RegularMultisection
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular

/-! # Extracting roots of equations of the split boundary of a smooth family -/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {S Y A E V : Scheme.{u}} (f : Y ⟶ S) (j : A ⟶ Y) (g : E ⟶ Y) (n : ℕ)

/-- On each fibre met by the test scheme, every omitted point is marked
by a section with a local equation admitting a root on the test scheme. -/
def BoundaryRoots : Prop :=
  ∀ y : Y, y ∉ Set.range j → f y ∈ Set.range (g ≫ f) →
    ∃ (σ : S ⟶ Y) (U : Y.Opens) (t : Γ(Y, U)),
      σ ≫ f = 𝟙 _ ∧ y ∈ Set.range σ ∧ ∃ h : y ∈ U,
        σ.ker.stalkIdeal y = Ideal.span {Y.presheaf.germ U y h t} ∧
        g.HasSectionRoot t n

theorem BoundaryRoots.precomp {f : Y ⟶ S} {j : A ⟶ Y} {g : E ⟶ Y} {n : ℕ}
    (h : BoundaryRoots f j g n) (i : V ⟶ E) : BoundaryRoots f j (i ≫ g) n := by
  rintro y hy ⟨x, hx⟩
  obtain ⟨σ, U, t, hs, hp, hm, he, hr⟩ := h y hy ⟨i x, hx⟩
  exact ⟨σ, U, t, hs, hp, hm, he, hr.precomp i⟩

variable {n} {k : Type u} [Field k] [IsIntegral S] [IsIntegral Y] [Nonempty A]
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated f]
    [SmoothOfRelativeDimension 1 f] [IsOpenImmersion j]

private theorem mem_basicOpen_of_regular {U : Y.Opens} [Nonempty U]
    (t : Γ(Y, U)) (ht : _root_.IsRegular t) : genericPoint Y ∈ Y.basicOpen t := by
  have h := Classical.arbitrary U
  rw [Y.mem_basicOpen t _ ((genericPoint_specializes h.val).mem_open U.isOpen h.property)]
  change IsUnit (Y.germToFunctionField U t)
  rw [isUnit_iff_ne_zero]
  exact fun he => ht.ne_zero (Y.germToFunctionField_injective U (he.trans (map_zero _).symm))

/-- Over a dense open of the smooth locus, one integral affine étale
chart extracts all the roots, including when the boundary is empty. -/
theorem exists_boundary_roots_of_regular (hS : IsRegular S) (hb : HasSplitBoundary f j)
    (hn : IsUnit (n : Γ(S, ⊤))) :
    ∃ (V : Scheme.{u}) (i : V ⟶ A), IsIntegral V ∧ IsAffine V ∧ Etale i ∧
      BoundaryRoots f j (i ≫ j) n := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨m, s, hs⟩ := hb
  choose U t hu ht he using fun a =>
    Scheme.Hom.exists_section_equation f (s.point a) (s.over a) (genericPoint S)
  let R := ⨅ a, s.point a ⁻¹ᵁ U a
  have hr : genericPoint S ∈ R := by
    change genericPoint S ∈ (R : Set S)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr hu
  let W := ⨅ a, Y.basicOpen (t a)
  have hw : genericPoint Y ∈ W := by
    change genericPoint Y ∈ (W : Set Y)
    rw [Opens.coe_iInf]
    apply Set.mem_iInter.mpr
    intro a
    have : Nonempty (U a) := ⟨⟨_, hu a⟩⟩
    exact mem_basicOpen_of_regular _ (ht a)
  have : IsDominant f := ⟨f.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  obtain ⟨x, hx⟩ := (genericPoint_spec Y).mem_open_set_iff j.isOpenMap.isOpen_range |>.mpr
    (by simpa only [Set.univ_inter] using Set.range_nonempty j)
  have hx' : x ∈ j ⁻¹ᵁ (W ⊓ f ⁻¹ᵁ R) := by
    change j x ∈ W ∧ f (j x) ∈ R
    rwa [hx, map_genericPoint_of_isDominant f, and_iff_right hw]
  obtain ⟨D, hd, dx, hsub⟩ := exists_isAffineOpen_mem_and_subset hx'
  have : IsAffine D.toScheme := hd
  have : Nonempty D.toScheme := ⟨⟨x, dx⟩⟩
  let p := D.ι ≫ j ≫ f
  have hn' : IsUnit (n : Γ(D.toScheme, ⊤)) := by
    simpa only [map_natCast] using hn.map p.appTop.hom
  have hn0 : n ≠ 0 := fun h => hn.ne_zero (by rw [h, Nat.cast_zero])
  have hle (a) : ⊤ ≤ (D.ι ≫ j) ⁻¹ᵁ Y.basicOpen (t a) := fun z _ =>
    (show W ≤ Y.basicOpen (t a) from iInf_le _ a) (hsub z.property).1
  obtain ⟨L, i, _, _, _, hi⟩ := Scheme.Hom.exists_etale_section_roots (D.ι ≫ j)
    Finset.univ U t hle hn' hn0
  have hL := isRegular_of_smooth (i ≫ p) inferInstance hS
  have := (isRegular_iff_regular_stalks _).mp hL |>.1
  have := isNormal_of_isRegular _ hL
  obtain ⟨O, _, ho, hO⟩ := IsNormal.exists_isAffineOpen_isIntegral_nhd (Classical.arbitrary L)
  refine ⟨O.toScheme, O.ι ≫ i ≫ D.ι, hO, ho, inferInstance, ?_⟩
  rintro y hy ⟨z, hz⟩
  obtain ⟨a, b, rfl⟩ := hs y hy
  have hR : f (s.point a b) ∈ R := hz ▸ (hsub (i (O.ι z)).property).2
  rw [← Scheme.Hom.comp_apply, s.over] at hR
  have hm : s.point a b ∈ U a := (show R ≤ s.point a ⁻¹ᵁ U a from iInf_le _ a) hR
  refine ⟨s.point a, U a, t a, s.over a, ⟨b, rfl⟩, hm, he a _ hm, ?_⟩
  rw [Category.assoc, Category.assoc]
  exact (hi a (Finset.mem_univ _)).precomp _

include r in
/-- Specialization to a smooth base over a field. -/
theorem exists_boundary_roots (hb : HasSplitBoundary f j) (hn : IsUnit (n : k)) :
    ∃ (V : Scheme.{u}) (i : V ⟶ A), IsIntegral V ∧ IsAffine V ∧ Etale i ∧
      BoundaryRoots f j (i ≫ j) n := by
  apply exists_boundary_roots_of_regular f j (isRegular_of_smooth_over_field r) hb
  simpa using hn.map ((Scheme.ΓSpecIso (.of k)).inv ≫ r.appTop).hom

end AlgebraicGeometry
