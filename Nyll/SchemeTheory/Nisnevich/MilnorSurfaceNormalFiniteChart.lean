/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNormalDescent
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceFiniteChart

import Nyll.SchemeTheory.Morphisms.ArithmeticClosedPoint

/-! # A finite normalization criterion for a possibly singular surface point

Only normality is imposed on the local rings on the finite models.
The point over the boundary can be singular.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] smallNisnevichGrothendieck IsNormal.stalk_normal

variable {X : Scheme.{u}} {C : Type v} [AddCommGroup C]

/-- Finite pointed neighbourhoods admit a branch character compatible with
the downstairs character under the sum over branches above each curve. -/
def HasNormalFiniteChartExtensions (x : X) (I : X.IdealSheafData)
    (φ : BranchTerms (I.stalkIdeal x) →+ C) : Prop :=
  ∀ (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y] [IsNormal Y] [JacobsonSpace Y]
    (g : Y ⟶ X) [IsFinite g] [IsDominant g] (w : closedPoints Y), g w.val = x →
    coheight w.val = 2 →
      EtaleAt g w.val → IsIso (g.residueFieldMap w.val) →
        ∃ ψ : BranchTerms ((I.comap g).stalkIdeal w.val) →+ C,
          branchRelations ((I.comap g).stalkIdeal w.val) ≤ ψ.ker ∧
          ∀ (p : Branch x) (h : p.val ∉ I.support) (a : K (X.residueField p.val) 1),
            (∑ᶠ q : {q : Branch w.val // g q.val = p.val},
              ψ (Branch.putTerm (I.comap g) q.val (Branch.notMem_over g I h q.val q.property)
                (Branch.pullResidue g q.val q.property a))) = φ (Branch.putTerm I p h a)

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (q : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType q] [QuasiCompact q] {x : X}
    (hd : coheight x = 2) (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)
    (φ : BranchTerms (I.stalkIdeal x) →+ C) (hx : x ∈ closedPoints X)

include q hi hx in
theorem hasChartExtensions_of_normal_finite (h : HasNormalFiniteChartExtensions x I φ) :
    HasChartExtensions hd I φ := by
  intro P _ _ _ _ y c he
  obtain rfl : x = schemeMap P y := c.over.symm
  obtain ⟨Z, g, i, hZ, hn, hf, hg, ho, e⟩ := exists_finite_normal_chart q (schemeMap P)
  have := (g ≫ q).arithmetic_noetherian
  have := (g ≫ q).arithmetic_jacobson
  let w : closedPoints Z := ⟨i y, chart_closed i g (schemeMap P) e y hx⟩
  obtain ⟨ψ, hψ, ep⟩ := h Z g w (chart_over i g (schemeMap P) e y) (chart_coheight i y he)
    (chart_etaleAt i g (schemeMap P) e y) (chart_residue_iso i g (schemeMap P) e y c)
  exact ⟨restrictBranchCharacter i g (schemeMap P) e y I ψ,
    restrictBranchCharacter_relations i g (schemeMap P) e y I ψ hψ,
    (comp_chartBranchPull_iff_open_finsum g I i e hi c hd he φ ψ).mpr ep⟩

include q hi hx in
theorem exists_point_character_of_normal_finite (h : HasNormalFiniteChartExtensions x I φ) :
    ∃ a : PointH (relative (symbolsFunctor 2) I) x 2 →+ C,
      a.comp (interiorPoint hd I) = φ :=
  (hasChartExtensions_iff_of_normal hd I hi φ).mp
    (hasChartExtensions_of_normal_finite q hd I hi φ hx h)

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
