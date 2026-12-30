/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.PointCharacter
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TestCharacter
public import Nyll.EtaleFundamentalGroups.CoveringData.Characters

/-! # The abelian covering datum of a discrete quotient

The target need only be torsion. On each test curve the image is finite,
and the character on its fundamental group agrees with the point character
for every path, before passing to kernels.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k E L : Type u} [Field k] [Finite k] [Field E] [Finite E]
    [Field L] [IsSepClosed L] {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ)

/-- The labelled point and curve characters attached to the quotient map. -/
def characterData : CoveringDatum.Characters p (Multiplicative T) where
  point := by
    intro F _ _ x
    exact (existsUnique_pointCharacter F (φ (fieldClass p x)) (ht _)).exists.choose
  curve := by
    intro Y _ i _ _ A _ _ w
    exact (exists_testCharacter p ht φ hφ i w).choose
  compat := by
    intro Y _ i _ _ A _ _ w F _ _ x s
    apply (existsUnique_pointCharacter F (φ (fieldClass p (x ≫ i))) (ht _)).unique
    · let := Fintype.ofFinite F
      apply (exists_testCharacter p ht φ hφ i w).choose_spec x
      exact ⟨SeparableClosure F, inferInstance, inferInstance, inferInstance, inferInstance, s, rfl⟩
    · exact (existsUnique_pointCharacter F (φ (fieldClass p (x ≫ i))) (ht _)).exists.choose_spec

omit [IsIntegral X] in
theorem characterData_point (x : Spec (.of E) ⟶ X) :
    let := Fintype.ofFinite E
    (characterData p ht φ hφ).point x (FiniteField.frobeniusAlgEquivOfAlgebraic E
      (SeparableClosure E)) = Multiplicative.ofAdd (φ (fieldClass p x)) :=
  (existsUnique_pointCharacter E (φ (fieldClass p x)) (ht _)).exists.choose_spec

omit [IsIntegral X] in
theorem characterData_curve {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ X) [IsFinite i]
    [SmoothOfRelativeDimension 1 (i ≫ p)] (w : Spec (.of L) ⟶ Y)
    (x : Spec (.of E) ⟶ Y) (g : π₁ᵉᵗ(w)) (hg : IsFieldFrobenius w x g) :
    (characterData p ht φ hφ).curve i w g = Multiplicative.ofAdd (φ (fieldClass p (x ≫ i))) :=
  (exists_testCharacter p ht φ hφ i w).choose_spec x g hg

/-- Kerz–Schmidt, first step of Proposition 8.6. Incidence is imposed
at all finite-field-valued points of every smooth curve finite over X. -/
theorem exists_abelian_datum (H : AddSubgroup (Classes p)) (ho : IsOpen (H : Set (Classes p)))
    (hd : H.map (degree p) ≠ ⊥) :
    ∃ D : CoveringDatum p, D.IsAbelian ∧
      ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X) (n : ℕ),
        let := Fintype.ofFinite F
        FiniteField.frobeniusAlgEquivOfAlgebraic F (SeparableClosure F) ^ n ∈ D.point x ↔
          n • fieldClass p x ∈ H := by
  have := QuotientAddGroup.discreteTopology ho
  let χ := characterData p (quotient_torsion p H ho hd) (QuotientAddGroup.mk' H)
    QuotientAddGroup.continuous_mk
  refine ⟨χ.datum, χ.isAbelian, ?_⟩
  intro F _ _ x n fin
  change χ.point x (FiniteField.frobeniusAlgEquivOfAlgebraic F (SeparableClosure F) ^ n) = 1 ↔ _
  rw [map_pow, show χ.point x _ = _ from characterData_point p _ _ _ x,
    ← ofAdd_nsmul, ← map_nsmul, ofAdd_eq_one]
  exact QuotientAddGroup.eq_zero_iff _

end HigherDimensionalClassFieldTheory.Wiesend
