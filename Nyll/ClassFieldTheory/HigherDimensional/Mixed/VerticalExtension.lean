/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ImageDimension
public import Nyll.SchemeTheory.Morphisms.ExtendFromCurve
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.FieldPoint
import Nyll.SchemeTheory.FunctionFields.OpenImmersion

/-! # Extension on a vertical curve with varying finite ground fields -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

attribute [local instance] IsVariety.toIsIntegral

variable {k E : Type u} [Field k] [Finite k] [Field E] [Finite E]
    {X Y C : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNormal C]

/-- A map to any proper integral scheme over a finite field extends from
a dense open of a proper normal curve over a possibly different finite
field. Both structure morphisms descend to the same prime field. -/
theorem extend_from_vertical_curve
    (c : C ⟶ Spec (.of E)) [IsCurve E c] [IsProper c]
    (q : X ⟶ Spec (.of k)) [IsProper q] (l : Y ⟶ C) [IsOpenImmersion l] (i : Y ⟶ X) :
    ∃ f : C ⟶ X, IsProper f ∧ l ≫ f = i := by
  have : IsIntegral C := inferInstance
  let b := specULiftZIsTerminal.from (Spec (.of k))
  let t := specULiftZIsTerminal.from (Spec (.of E))
  have : IsFinite b := isFinite_fieldPoint (𝟙 _) b
  have : IsFinite t := isFinite_fieldPoint (𝟙 _) t
  have hc : IsClosed ({(q ≫ b) (genericPoint X)} : Set (Spec (.of (ULift.{u} ℤ)))) := by
    simpa only [Set.image_singleton, Scheme.Hom.comp_apply] using
      b.isClosedMap {q (genericPoint X)} isClosed_singleton
  let v : closedPoints (Spec (.of (ULift.{u} ℤ))) := ⟨_, mem_closedPoints_iff.mpr hc⟩
  obtain ⟨r, _, hr⟩ := vertical_structure_of_generic (q ≫ b) v rfl
  have hv : (c ≫ t) (genericPoint C) = v.val := by
    have : IsDominant l := l.isDominant_of_isOpenImmersion
    rw [specULiftZIsTerminal.hom_ext (c ≫ t) (specULiftZIsTerminal.from C),
      ← generic_base_eq l]
    exact vertical_base v (i ≫ r) _
  obtain ⟨d, _, hd⟩ := vertical_structure_of_generic (c ≫ t) v hv
  have : IsProper (r ≫ primeMap v) := by rw [hr]; infer_instance
  have : IsProper (d ≫ primeMap v) := by rw [hd]; infer_instance
  have : IsProper r := IsProper.of_comp r (primeMap v)
  have : IsProper d := IsProper.of_comp d (primeMap v)
  have : IsCurve (PrimeField v) d :=
    { toIsIntegral := inferInstance
      topologicalKrullDim_eq_one := IsCurve.topologicalKrullDim_eq_one (f := c) }
  have : IsProperVariety (PrimeField v) r := { toIsIntegral := inferInstance }
  obtain ⟨f, hf, he⟩ := extend_from_open_curve d r l i (vertical_commutes v _ _ i)
  have : IsProper (f ≫ r) := by rw [hf]; infer_instance
  exact ⟨f, IsProper.of_comp f r, he⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
