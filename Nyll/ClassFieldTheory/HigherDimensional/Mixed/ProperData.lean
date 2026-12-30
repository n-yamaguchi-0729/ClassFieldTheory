/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataAbelian
public import Nyll.SchemeTheory.Morphisms.SmoothGenericOpen
import Nyll.SchemeTheory.Morphisms.SmoothCurve

/-! # Kerz–Schmidt 3.4. Tameness from a proper fibration -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X Y R : Scheme.{u}}

omit [Finite k] in
/-- Every relative boundary point on a normalized curve of a proper
family already lies on the curve. -/
theorem isEmpty_relativeBoundary (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    [QuasiCompact p] [IsSeparated p] (g : X ⟶ R) [IsProper g] :
    IsEmpty (RelativeBoundary p g) := by
  refine ⟨fun T => ?_⟩
  have : IsProper (T.j ≫ T.b) := by rw [T.hb]; infer_instance
  have : IsProper T.j := IsProper.of_comp T.j T.b
  have : IsDominant T.j := T.j.isDominant_of_isOpenImmersion
  have : Surjective T.j :=
    surjective_of_isDominant_of_isClosed_range T.j T.j.isClosedMap.isClosed_range
  exact T.missing (T.j.surjective T.x.val)

namespace Mixed

/-- **Remark 3.4.** It suffices to have a proper dominant map with smooth
generic fibre on an étale neighbourhood. Shrinking the base preserves
properness and makes the whole morphism smooth. -/
theorem TameOverCurve.of_proper_smooth_generic (D : SplittingRule X)
    [IsIntegral Y] (i : Y ⟶ X) [Etale i] (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d]
    (g : Y ⟶ R) [IsProper g] [IsDominant g]
    [Smooth (g.fiberToSpecResidueField (genericPoint R))] :
    TameOverCurve D := by
  have : IsIntegral R := inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian d
  have : Smooth (pullback.snd g (R.fromSpecResidueField (genericPoint R))) :=
    inferInstanceAs (Smooth (g.fiberToSpecResidueField (genericPoint R)))
  obtain ⟨U, hU, ha, _⟩ := exists_smooth_open_of_generic_square g _ _ (.of_hasPullback _ _)
  have : Nonempty U.toScheme := ⟨⟨_, hU⟩⟩
  have : IsAffine U.toScheme := ha
  have := isIntegral_of_isOpenImmersion U.ι
  have := smoothOfRelativeDimension_one_of_isCurve k d
  have : SmoothOfRelativeDimension 1 (U.ι ≫ d) := smoothOfRelativeDimension_comp 0 1 _ _
  have := SmoothOfRelativeDimension.isCurve (k := k) (U.ι ≫ d)
  have : Surjective g := surjective_of_isDominant_of_isClosed_range g g.isClosedMap.isClosed_range
  let a := pullback.fst g U.ι
  let h := pullback.snd g U.ι
  have : Nonempty ↥(pullback g U.ι) := (h.surjective (Classical.arbitrary _)).nonempty
  have := isIntegral_of_isOpenImmersion a
  apply TameOverCurve.vertical (a ≫ i) (U.ι ≫ d) h
  intro T
  exact ((isEmpty_relativeBoundary (h ≫ U.ι ≫ d) h).false T).elim

end Mixed

end HigherDimensionalClassFieldTheory.Wiesend
