/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRaw
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportFieldLifts

/-! # Pointed integral refinements of Nisnevich covering sieves -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace

variable {X : Scheme.{u}} {U : X.Etale}

/-- Refine a Nisnevich cover near a point without changing its residue field. -/
theorem exists_pointed_in_sieve [IsLocallyNoetherian X] [IsNormal X]
    (x : U.left) (A : Sieve U) (hA : A ∈ X.smallNisnevichTopology U) :
    ∃ (V : X.Etale) (_ : IsIntegral V.left) (f : V ⟶ U) (y : V.left),
      f.left y = x ∧ Function.Bijective (f.left.residueFieldMap y).hom ∧ A f := by
  obtain ⟨W, j, hj, q, hq⟩ := hA (U.left.fromSpecResidueField x)
  have : Etale (show W.left ⟶ X from W.hom) := W.prop
  let z : Spec (U.left.residueField x) := closedPoint (U.left.residueField x)
  obtain ⟨D, hD, _, hI⟩ := exists_integral_open (X := X) (Y := W.left) W.hom
    (show q z ∈ (⊤ : W.left.Opens) from trivial)
  have hr : Set.range q ⊆ Set.range D.ι := by
    rw [Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    exact (Subsingleton.elim z w) ▸ hD
  let V := openTest W D
  let i := openInclusion W D
  let f := i ≫ j
  let a := IsOpenImmersion.lift D.ι q hr
  have he : a ≫ f.left = U.left.fromSpecResidueField x := by
    change IsOpenImmersion.lift D.ι q hr ≫ D.ι ≫ j.left = U.left.fromSpecResidueField x
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact hq
  obtain ⟨y, hy, hb⟩ := exists_residue_bijective f.left a he
  exact ⟨V, hI, f, y, hy, hb, A.downward_closed hj i⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
