/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.FiniteFieldClass
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Functoriality
public import Nyll.EtaleFundamentalGroups.Frobenius.Spectrum

/-! # Reciprocity on arbitrary finite-field-valued points -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k E Ω : Type u} [Field k] [Finite k] [Field E] [Finite E]
    [Field Ω] [IsSepClosed Ω] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (z : Spec (.of Ω) ⟶ X)

/-- The Artin image of a point over a finite field is the Frobenius of
its field of definition, including non-minimal fields of definition. -/
theorem reciprocity_fieldPoint (x : Spec (.of E) ⟶ X) :
    reciprocity p z (ChowZero.fieldPoint p x) = Additive.ofMul (fieldPointFrobenius z x) := by
  let y := ξ E (SeparableClosure E)
  have := LocallyOfFiniteType.jacobsonSpace p
  have := ChowZero.isFinite_fieldPoint p x
  change reciprocity p z (ChowZero.classOf p (ZeroCycle.push x (ZeroCycle.spectrumPoint E))) = _
  apply Additive.toMul.injective
  rw [reciprocity_classOf, ← artin_push (𝟙 _) y p z x, ZeroCycle.spectrumPoint,
    artin_point, closedPointFrobenius_spec]
  change abelianFundamentalGroupHom y x z (fieldPointFrobenius y (E := E) (𝟙 _)) =
    fieldPointFrobenius z x
  rw [fieldPointFrobenius_map, Category.id_comp]

end HigherDimensionalClassFieldTheory
