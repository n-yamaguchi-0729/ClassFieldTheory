/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureTransfer

/-! # Detecting a zero local boundary on a Nisnevich chart

A punctured germ of positive degree has zero boundary if and only
if it vanishes on a pointed étale neighbourhood. This follows from
the localization sequence, local vanishing of positive cohomology
and excision for cohomology with supports. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open MilnorSupport

variable {P : X.Etale} {D E L H : P.left.Opens} {y : P.left}
    {G : Sheaf P.left.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (t : (restrictSheaf P).obj F ≅ G)

variable (c : PointExcision (schemeMap P) x y)

theorem germBoundary_zero_of_germPull_eq_zero (d : Germ F x n)
    (h : germPull t c n d = 0) : germBoundary F x n d = 0 := by
  let g := (terminal_open X).from P
  have e : germPull t c n d = chartGerm t y n 0 := h.trans (map_zero _).symm
  exact (germBoundary_of_chart t c (U := ⊤) trivial g 0 0
    (by rw [map_zero, map_zero]) d e).trans (map_zero _)

variable [IsLocallyNoetherian X] [IsNormal X]

theorem germBoundary_eq_zero_iff_exists_chart (d : Germ F x (n + 1)) :
    germBoundary F x (n + 1) d = 0 ↔
      ∃ (P : X.Etale) (_ : IsIntegral P.left) (_ : IsNoetherian P.left) (_ : IsNormal P.left)
        (y : P.left) (c : PointExcision (schemeMap P) x y),
          ∀ (G : Sheaf P.left.smallNisnevichTopology AddCommGrpCat.{u + 1})
            (t : (restrictSheaf P).obj F ≅ G), germPull t c (n + 1) d = 0 := by
  constructor
  · intro h
    obtain ⟨U, hu, a, rfl⟩ := (germBoundary_eq_zero_iff d).mp h
    obtain ⟨P, hI, hN, g, y, c, he⟩ := exists_pointExcision hu a
    have hl : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian (schemeMap P)
    have hn : IsNoetherian P.left := {}
    have ho : IsNormal P.left := isNormal_of_etale (schemeMap P)
    exact ⟨P, hI, hn, ho, y, c, fun _ t => germPull_eq_zero_of_res t c hu g a he⟩
  · rintro ⟨P, _, _, _, y, c, h⟩
    exact germBoundary_zero_of_germPull_eq_zero (Iso.refl _) c d (h _ (Iso.refl _))

/-- One may detect the kernel on an affine chart. -/
theorem exists_affine_chart_of_germBoundary_eq_zero (d : Germ F x (n + 1))
    (h : germBoundary F x (n + 1) d = 0) :
    ∃ (P : X.Etale) (_ : IsAffine P.left) (_ : IsIntegral P.left) (_ : IsNoetherian P.left)
      (_ : IsNormal P.left) (y : P.left) (c : PointExcision (schemeMap P) x y),
        ∀ (G : Sheaf P.left.smallNisnevichTopology AddCommGrpCat.{u + 1})
          (t : (restrictSheaf P).obj F ≅ G), germPull t c (n + 1) d = 0 := by
  obtain ⟨U, hu, a, rfl⟩ := (germBoundary_eq_zero_iff d).mp h
  obtain ⟨P, hI, hN, g, y, c, he⟩ := exists_pointExcision hu a
  obtain ⟨D, hD, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (⊤ : P.left.Opens) from trivial)
  let Q := openTest P D
  let z : Q.left := ⟨y, hy⟩
  have : Nonempty Q.left := ⟨z⟩
  have hi : IsIntegral Q.left := isIntegral_of_isOpenImmersion D.ι
  have : NoetherianSpace Q.left := D.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsLocallyNoetherian Q.left := LocallyOfFiniteType.isLocallyNoetherian (schemeMap Q)
  have hn : IsNoetherian Q.left := {}
  have ho : IsNormal Q.left := isNormal_of_etale (schemeMap Q)
  have e : PointExcision (schemeMap Q) x z := c.shrink D hy
  refine ⟨Q, hD, hi, hn, ho, z, e, fun _ t =>
    germPull_eq_zero_of_res t e hu (openInclusion P D ≫ g) a ?_⟩
  rw [← res_comp, he, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
