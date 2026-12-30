/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBranchChartExists
public import Nyll.SchemeTheory.Nisnevich.PointExcisionAt
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormalizationBranches
public import Nyll.SchemeTheory.Morphisms.ClosedPointPreimage
public import StacksFrontier.AlgebraicGeometry.Chow.RationalFunctions.Etale

/-! # Branches at a marked point of a finite morphism -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}}

open Stacks.Chow

attribute [local instance] isIntegral_integralComponentAt

namespace NormalizedComponent

variable {p : X} {q : Y}

/-- Closed points on the normalization above a given closed point of the ambient scheme. -/
abbrev Fiber (A : NormalizedComponent p) (x : closedPoints X) :=
  {s : closedPoints A.scheme // A.inclusion s.val = x.val}

instance finite_fiber (A : NormalizedComponent p) (x : closedPoints X) : Finite (A.Fiber x) :=
  finite_normalization_branches A.inclusion x

theorem closed_of_inclusion (A : NormalizedComponent p) (x : closedPoints X)
    (s : A.scheme) (hs : A.inclusion s = x.val) : s ∈ closedPoints A.scheme :=
  A.inclusion.preimage_closedPoints_subset_closedPoints
    (show A.inclusion s ∈ closedPoints X from hs.symm ▸ x.property)

variable (f : Y ⟶ X) (w : closedPoints Y) (x : closedPoints X)
    (hw : f w.val = x.val) (he : EtaleAt f w.val) (hi : IsIso (f.residueFieldMap w.val))

include he in
theorem coheight_of_specializes (h : q ⤳ w.val) : coheight (f q) = coheight q := by
  obtain ⟨U, _, hu, _⟩ := exists_isAffineOpen_etale_comp_ι_of_etaleAt f _ he
  let t : U.toScheme := ⟨q, h.mem_open U.isOpen hu⟩
  exact (coheight_eq_of_etale (U.ι ≫ f) t).trans (coheight_eq_of_etale U.ι t).symm

variable (A : NormalizedComponent p)

include hw in
theorem map_in_fiber (B : NormalizedComponent q) (e : f q = p) (t : B.Fiber w) :
    A.inclusion (A.map B f e t.val.val) = x.val :=
  (A.map_over B f e t.val.val).trans ((congrArg f t.property).trans hw)

/-- A normalized branch over the marked point maps to a normalized branch downstairs. -/
def mapFiber (B : NormalizedComponent q) (e : f q = p) (t : B.Fiber w) : A.Fiber x :=
  let h := map_in_fiber f w x hw A B e t
  ⟨⟨A.map B f e t.val.val, A.closed_of_inclusion x _ h⟩, h⟩

variable [IsLocallyNoetherian X]

include hw he hi in
theorem exists_covering_chart (s : A.Fiber x) :
    ∃ c : A.Chart f s.val.val w.val, c.Covers := by
  have hx : IsClosed ({f w.val} : Set X) := by rw [hw]; exact x.property
  obtain ⟨P, i, z, hz, _, _, h⟩ := exists_open_pointExcision f w.val hx he
  exact A.exists_chart_of_excision f s.val.val w.val i z hz h (s.property.trans hw.symm)

include hw he hi in
theorem pointed_mapFiber (B : NormalizedComponent q) (e : f q = p) (t : B.Fiber w) :
    (maximalIdeal (A.scheme.presheaf.stalk (A.map B f e t.val.val))).map
        ((A.map B f e).stalkMap t.val.val).hom = maximalIdeal (B.scheme.presheaf.stalk t.val.val) ∧
      Function.Surjective (ResidueField.map ((A.map B f e).stalkMap t.val.val).hom) := by
  obtain ⟨c, hc⟩ := exists_covering_chart f w x hw he hi A (mapFiber f w x hw A B e t)
  exact c.pointed hc B e t.val.val t.property rfl

end NormalizedComponent

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
