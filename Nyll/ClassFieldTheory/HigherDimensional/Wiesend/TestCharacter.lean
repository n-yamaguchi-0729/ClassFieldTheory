/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenCurveCharacter
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TestCurve

/-! # Restricting a discrete Wiesend character to a test curve -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k E L : Type u} [Field k] [Finite k] [Field E] [Finite E]
    [Field L] [IsSepClosed L] {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ)

/-- The value in the class group at a finite-field-valued point includes
the residue multiplicity. -/
def fieldClass (x : Spec (.of E) ⟶ X) : Classes p :=
  let := LocallyOfFiniteType.jacobsonSpace p
  let := ZeroCycle.isFinite_fieldPoint p x
  cycles p (ZeroCycle.fieldPoint x)

omit [QuasiCompact p] in
theorem fieldClass_fromSpecResidueField (x : closedPoints X) :
    let := p.finite_residueField_of_closed x
    fieldClass p (E := X.residueField x.val) (X.fromSpecResidueField x.val) =
      cycles p (ZeroCycle.point x) := by
  intro fin
  have := LocallyOfFiniteType.jacobsonSpace p
  exact congrArg (cycles p) (ZeroCycle.fieldPoint_fromSpecResidueField x)

omit [QuasiCompact p] in
theorem reciprocity_fieldClass [IsIntegral X] (z : Spec (.of L) ⟶ X)
    (x : Spec (.of E) ⟶ X) :
    reciprocity p z (fieldClass p x) = Additive.ofMul (fieldPointFrobenius z x) := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have := ZeroCycle.isFinite_fieldPoint p x
  exact (reciprocity_cycles p z _).trans (artin_fieldPoint p z x)

variable [IsIntegral Y] (i : Y ⟶ X) [IsFinite i] [SmoothOfRelativeDimension 1 (i ≫ p)]
    (w : Spec (.of L) ⟶ Y)

omit [Finite k] in
/-- Smooth curve tests have the dimension used in the class group. -/
theorem test_isCurve : IsCurve k (i ≫ p) where
  toIsIntegral := inferInstance
  topologicalKrullDim_eq_one := by
    simpa only [Nat.cast_one] using topologicalKrullDim_eq_of_smoothOfRelativeDimension (i ≫ p) 1

include ht hφ in
/-- Each test curve carries a character with the prescribed values at
every point. The construction is valid even for unrestricted wild ramification. -/
theorem exists_testCharacter :
    ∃ χ : π₁ᵉᵗ(w) →ₜ* Multiplicative T,
      ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ Y) (g : π₁ᵉᵗ(w)),
        IsFieldFrobenius w x g → χ g = Multiplicative.ofAdd (φ (fieldClass p (x ≫ i))) := by
  have := test_isCurve p i
  let v := fromTest p (i ≫ p) i rfl
  have hv : Continuous v := continuous_fromTest p (i ≫ p) i rfl
  obtain ⟨ψ, ⟨hψ, he⟩, _⟩ :=
    existsUnique_curveCharacter (i ≫ p) w ht (φ.comp v) (hφ.comp hv)
  let u : TopologicalAbelianization π₁ᵉᵗ(w) →ₜ* Multiplicative T :=
    ⟨ψ.toMultiplicativeRight, hψ⟩
  refine ⟨u.comp (TopologicalAbelianization.mkₜ _), ?_⟩
  intro F _ _ x g hg
  have := LocallyOfFiniteType.jacobsonSpace (i ≫ p)
  have := LocallyOfFiniteType.jacobsonSpace p
  have := ZeroCycle.isFinite_fieldPoint (i ≫ p) x
  apply Multiplicative.ext
  change ψ (Additive.ofMul (TopologicalAbelianization.mk _ g)) =
    φ (cycles p (ZeroCycle.fieldPoint (x ≫ i)))
  rw [hg.abelian, ← artin_fieldPoint (i ≫ p) w x, ← curveArtin_curveCycles,
    ← AddMonoidHom.comp_apply, he, AddMonoidHom.comp_apply, ZeroCycle.fieldPoint_comp]
  exact congrArg φ (fromTest_cycles p (i ≫ p) i rfl (ZeroCycle.fieldPoint x))

end HigherDimensionalClassFieldTheory.Wiesend
