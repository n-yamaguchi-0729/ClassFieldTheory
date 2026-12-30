/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.Punctures
public import Nyll.SchemeTheory.Nisnevich.OpenSequence
public import Nyll.SchemeTheory.Nisnevich.SupportDimension

import StacksFrontier.AlgebraicGeometry.Chow.RationalFunctions.Etale

/-! # Representability on zero- and one-dimensional supports

The codimension bound on the small Nisnevich site produces actual
supports in the original scheme. In the top two degrees the supports
are controlled by finitely many points. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {A B C U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

theorem openRes_zero_of_le (h : A ≤ U) (k : B ≤ U) (i : A ≤ B) (a : OpenH F U n)
    (ha : openRes F k n a = 0) : openRes F h n a = 0 :=
  (openRes_comp i k a).symm.trans ((congrArg (openRes F i n) ha).trans (map_zero _))

theorem isClosed_of_not_mem_punctured (S : Finset (closedPoints X))
    {x : X} (hx : x ∉ punctured S) : IsClosed ({x} : Set X) := by
  by_contra h
  exact hx ((mem_punctured S x).mpr fun p _ he =>
    h (he ▸ (mem_closedPoints_iff.mp p.property)))

variable [IsNoetherian X]

theorem exists_openRes_zero_of_codimension (a : OpenH F U n) :
    ∃ (A : X.Opens) (h : A ≤ U), openRes F h n a = 0 ∧
      ∀ x ∈ U, x ∉ A → n ≤ coheight x := by
  have : NoetherianSpace (testObj U).left := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  obtain ⟨D, hd, hc⟩ := exists_vanishing_open_of_codimension n a
  let A : X.Opens := ⟨U.ι '' (D : Set (testObj U).left),
    U.ι.isOpenEmbedding.isOpenMap _ D.isOpen⟩
  have h : A ≤ U := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have hr : Set.range (testMap h).left ⊆ Set.range (openInclusion (testObj U) D).left := by
    rw [range_openInclusion]
    intro z hz
    obtain ⟨y, hy, he⟩ := (mem_range_testMap h z).mp hz
    exact U.ι.isOpenEmbedding.injective he ▸ hy
  refine ⟨A, h, res_zero_of_range_subset _ _ hr a hd, fun x hx hn => ?_⟩
  let z : (testObj U).left := ⟨x, hx⟩
  exact (hc z (fun h' => hn ⟨z, h', rfl⟩)).trans (coheight_eq_of_etale U.ι z).symm.le

/-- A top-degree class is supported on finitely many closed points. -/
theorem exists_finite_support (hd : topologicalKrullDim X ≤ n) (a : OpenH F ⊤ n) :
    ∃ S : Finset (closedPoints X), openRes F (le_top : punctured S ≤ ⊤) n a = 0 := by
  obtain ⟨A, hA, ha, hc⟩ := exists_openRes_zero_of_codimension a
  obtain ⟨S, hs⟩ := exists_punctured A fun x hx =>
    isClosed_of_top_codimension hd (hc x trivial hx)
  exact ⟨S, openRes_zero_of_le _ hA hs.le a ha⟩

/-- In the preceding degree, after finitely many punctures, a class is
supported on a union of finitely many point closures of dimension at most one. -/
theorem exists_curve_support (hd : topologicalKrullDim X ≤ ((n + 1 : ℕ) : WithBot ℕ∞))
    (S : Finset (closedPoints X)) (a : OpenH F (punctured S) n) :
    ∃ E : Finset X, (∀ x ∈ E, height x ≤ 1) ∧
      openRes F (inf_le_left : punctured S ⊓ awaySet E ≤ punctured S) n a = 0 := by
  obtain ⟨A, hA, ha, hc⟩ := exists_openRes_zero_of_codimension a
  obtain ⟨E, he, hE⟩ := exists_awaySet A
  refine ⟨E, fun x hx => ?_, openRes_zero_of_le _ hA (inf_le_right.trans he.le) a ha⟩
  by_cases h : x ∈ punctured S
  · simpa only [Nat.cast_one] using
      height_le_of_dim_codimension hd (hc x h (hE x hx))
  rw [height_of_isClosed (isClosed_of_not_mem_punctured S h)]
  exact zero_le

end AlgebraicGeometry.Scheme.Nisnevich
