/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ProperTest
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.NormClassification
import Nyll.SchemeTheory.Morphisms.FiniteEtaleMultisection
import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts

/-! # Reciprocity over a finite field with an étale neighbourhood proper over a curve -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X Z D : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsSeparated p] [QuasiCompact p]
    (z : Spec (.of Ω) ⟶ X) (j : D ⟶ X) [Etale j]
    (c : Z ⟶ Spec (.of k)) [IsCurve k c] [Smooth c] (f : D ⟶ Z) [IsProper f]
    (hj : f ≫ c = j ≫ p)
    (hs : ∃ V : D.Opens, Nonempty V.toScheme ∧ Smooth (V.ι ≫ f))

include hj hs in
/-- For an étale neighbourhood proper over a smooth curve, a single
smooth point of the family suffices. We obtain the open-image assertion
and simultaneous descent for all primary characters. -/
theorem proper_family_criteria : HasOpenCurve p z ∧ PrimaryTrivial p := by
  have := (‹IsCurve k c›).toIsVariety.toIsIntegral
  have := smoothOfRelativeDimension_one_of_isCurve k c
  obtain ⟨V, _, _⟩ := hs
  obtain ⟨U, _, hu, _⟩ := Smooth.exists_isAffineOpen_isIntegral_nhd
    ((V.ι ≫ f) ≫ c) (Classical.arbitrary _)
  have : IsAffine U.toScheme := hu
  let a := U.ι ≫ V.ι
  have : IsOpenImmersion a := by unfold a; infer_instance
  have : Smooth (a ≫ f) := by unfold a; rw [Category.assoc]; infer_instance
  obtain ⟨n, hn⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace (a ≫ f)
  have := LocallyOfFiniteType.isLocallyNoetherian c
  have := QuasiCompact.compactSpace_of_compactSpace c
  have : IsNoetherian Z := ⟨⟩
  have h := proper_test p z c f j hj n (a ≫ f) (𝟙 Z) (Category.id_comp _) (fun _ => rfl)
    a (Category.comp_id _).symm
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := ⟨⟩
  apply TestCriterion.criteria
  apply TestCriterion.of_etale p (Category.id_comp _) (a ≫ j)
  rwa [Category.comp_id]

include hj hs in
/-- Kerz–Schmidt 8.2 in arbitrary relative dimension. The exact sequence
includes the topological degree-zero isomorphism. The norm assertions
are obtained by applying the open subgroup correspondence on the base. -/
theorem proper_family_reciprocity : ComponentSequence p z ∧ OpenCorrespondence p z := by
  obtain ⟨ho, ht⟩ := proper_family_criteria p z j c f hj hs
  have hc := ho.openCorrespondence ht
  exact ⟨ho.componentSequence hc, hc⟩

end HigherDimensionalClassFieldTheory.Wiesend
