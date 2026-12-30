/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianBasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceClosureComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointArithmeticSection
public import Mathlib.FieldTheory.Finite.Basic

/-! # Arithmetic Frobenius of a finite-field-valued point -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)
    {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X)

local notation "Ab" => TopologicalAbelianization.mk

/-- The arithmetic Frobenius of a finite-field-valued point, transported to
the specified geometric base point and taken modulo the closed commutator. -/
def fieldPointFrobenius : TopologicalAbelianization π₁ᵉᵗ(z) := by
  let := Fintype.ofFinite E
  let κ := SeparableClosure E
  let t := (nonempty_fiber_iso (ξ E κ ≫ x) z).some
  exact Ab π₁ᵉᵗ(z) (repointedFieldPointGaloisHom E κ x z t
    (FiniteField.frobeniusAlgEquivOfAlgebraic E κ))

/-- Any supplied separable closure and any path compute the same class. -/
theorem fieldPointFrobenius_eq (κ : Type u) [Field κ] [Algebra E κ]
    [IsSepClosure E κ] [IsSepClosed κ] (t : fiber (ξ E κ ≫ x) ≅ fiber z) :
    let := Fintype.ofFinite E
    fieldPointFrobenius z x = Ab π₁ᵉᵗ(z)
      (repointedFieldPointGaloisHom E κ x z t (FiniteField.frobeniusAlgEquivOfAlgebraic E κ)) := by
  intro fin
  let L := SeparableClosure E
  let e := IsSepClosure.equiv E L κ
  let w := fieldSourceClosureFiberIso x e
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E L
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic E κ
  have hστ : AlgEquiv.autCongr e σ = τ := by
    apply AlgEquiv.ext
    intro a
    change e (e.symm a ^ Fintype.card E) = a ^ Fintype.card E
    rw [map_pow, e.apply_symm_apply]
  let a := fieldSourceAbsoluteGaloisHom E L x σ
  have ha : w.conjAut a = fieldSourceAbsoluteGaloisHom E κ x τ := by
    rw [← hστ]
    exact fieldSourceClosureGroupEquiv_galois x e σ
  refine (abelian_conjAut_eq _ _ (nonempty_fiber_iso (ξ E L ≫ x) z).some (w ≪≫ t) a).trans ?_
  rw [Iso.trans_conjAut, ha]
  rfl

/-- Changing the geometric base point transports the Frobenius class canonically. -/
theorem abelianBasePoint_fieldPointFrobenius
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] (z' : Spec (.of Ω') ⟶ X) :
    abelianBasePoint z z' (fieldPointFrobenius z x) = fieldPointFrobenius z' x := by
  let κ := SeparableClosure E
  let t := (nonempty_fiber_iso (ξ E κ ≫ x) z).some
  let s := (nonempty_fiber_iso z z').some
  rw [fieldPointFrobenius_eq z x κ t, abelianBasePoint_mk _ _ s,
    fieldPointFrobenius_eq z' x κ (t ≪≫ s)]
  let := Fintype.ofFinite E
  let a := fieldSourceAbsoluteGaloisHom E κ x (FiniteField.frobeniusAlgEquivOfAlgebraic E κ)
  change Ab π₁ᵉᵗ(z') (s.conjAut (t.conjAut a)) = Ab π₁ᵉᵗ(z') ((t ≪≫ s).conjAut a)
  rw [Iso.trans_conjAut]

end AlgebraicGeometry.FiniteEtale
