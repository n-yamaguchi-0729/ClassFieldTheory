/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SlicePull
public import Nyll.SchemeTheory.Nisnevich.SliceSupported
public import Nyll.SchemeTheory.Nisnevich.OpenCoefficients
public import Nyll.SchemeTheory.Nisnevich.DivisorTest

/-! # Comparing cohomology with given coefficients on a chart

Write a pullback to an étale neighbourhood as a restriction in
the ambient site followed by an isomorphism of cohomology groups.
We allow an identification of the restricted sheaf with a sheaf
on the chart, as needed for the Milnor sheaves. -/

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

variable {P : X.Etale} {D E L : P.left.Opens} {y : P.left}
    {G : Sheaf P.left.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (t : (restrictSheaf P).obj F ≅ G)

/-- Cohomology of an open of an étale chart after identifying the coefficients. -/
def chartEquiv (D : P.left.Opens) (n : ℕ) :
    cohomology (openTest P D) F n ≃+ OpenH G D n :=
  (sliceOpen P D F n).trans (AddEquiv.ofBijective (openMap t.hom D n)
    (coeff_bijective _ t.hom n))

theorem chartEquiv_apply (a : cohomology (openTest P D) F n) :
    chartEquiv t D n a = openMap t.hom D n (sliceOpen P D F n a) := rfl

theorem chartEquiv_res (i : D ≤ E) (a : cohomology (openTest P E) F n) :
    chartEquiv t D n (res F (inside i) n a) = openRes G i n (chartEquiv t E n a) := by
  rw [chartEquiv_apply, chartEquiv_apply, sliceOpen_res, openMap_openRes]

/-- Pull back cohomology of an open to a subordinate open of the chart. -/
def chartPull (i : D ≤ P.hom ⁻¹ᵁ U) (n : ℕ) : OpenH F U n →+ OpenH G D n :=
  (openMap t.hom D n).comp (testOpenPull P i F n)

theorem chartPull_apply (i : D ≤ P.hom ⁻¹ᵁ U) (a : OpenH F U n) :
    chartPull t i n a = chartEquiv t D n (res F (toOpen P i) n a) := rfl

theorem chartPull_res (i : D ≤ P.hom ⁻¹ᵁ U) (j : E ≤ P.hom ⁻¹ᵁ V)
    (k : D ≤ E) (l : U ≤ V) (a : OpenH F V n) :
    chartPull t i n (openRes F l n a) = openRes G k n (chartPull t j n a) := by
  rw [chartPull, chartPull, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    testOpenPull_res P i j k l, openMap_openRes]

theorem chartPull_restrict (i : D ≤ P.hom ⁻¹ᵁ U) (j : E ≤ P.hom ⁻¹ᵁ U)
    (k : D ≤ E) (a : OpenH F U n) :
    chartPull t i n a = openRes G k n (chartPull t j n a) := by
  have h := chartPull_res t i j k le_rfl a
  rw [openRes_id] at h
  exact h

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
