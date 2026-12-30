/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.FieldPoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointGaloisNaturality
public import Nyll.GaloisCohomology.FieldTheory.FiniteFrobeniusTower

/-! # Arithmetic Frobenius under a morphism and under extension of scalars -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)
    {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X)

local notation "Ab" => TopologicalAbelianization.mk

/-- The Frobenius computed using a specified field of definition is functorial
in the target scheme, also for unrelated choices of geometric base points. -/
theorem fieldPointFrobenius_map (f : X ⟶ Y)
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] (y : Spec (.of Ω') ⟶ Y) :
    abelianFundamentalGroupHom z f y (fieldPointFrobenius z x) =
      fieldPointFrobenius y (x ≫ f) := by
  let κ := SeparableClosure E
  let s := (nonempty_fiber_iso (ξ E κ ≫ x) z).some
  let u := (nonempty_fiber_iso (z ≫ f) y).some
  obtain ⟨t, ht⟩ := exists_repointedFieldPointGaloisHom_pushforward
    E κ Ω f x (x ≫ f) rfl z (z ≫ f) rfl s
  rw [fieldPointFrobenius_eq z x κ s, abelianFundamentalGroupHom_mk _ _ _ u,
    ← abelianBasePoint_fieldPointFrobenius (z ≫ f) (x ≫ f) y,
    fieldPointFrobenius_eq (z ≫ f) (x ≫ f) κ t, abelianBasePoint_mk _ _ u]
  let := Fintype.ofFinite E
  rw [ht]
  rfl

/-- Extending the finite field of definition raises the original Frobenius to
the extension degree. The scheme and the geometric base point stay fixed. -/
theorem fieldPointFrobenius_extension {F : Type u} [Field F] [Finite F] [Algebra E F] :
    fieldPointFrobenius z (ξ E F ≫ x) =
      fieldPointFrobenius z x ^ Module.finrank E F := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  let κ := SeparableClosure F
  let : Algebra E κ := ((algebraMap F κ).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F κ := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic E κ := Algebra.IsAlgebraic.trans E F κ
  have : IsSepClosure E κ := ⟨inferInstance, inferInstance⟩
  let w := ξ E F ≫ x
  have hw : ξ F κ ≫ w = ξ E κ ≫ x :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) (fieldGeometricPoint_comp E F κ))
  let s := eqToIso (congrArg fiber hw)
  let t := (nonempty_fiber_iso (ξ E κ ≫ x) z).some
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F κ
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic E κ
  have hs : s.conjAut (fieldSourceAbsoluteGaloisHom F κ w σ) =
      fieldSourceAbsoluteGaloisHom E κ x (τ ^ Module.finrank E F) := by
    rw [← FiniteField.frobeniusAlgEquiv_restrictScalars E F κ]
    exact fieldSourceAbsoluteGaloisHom_eqToIso E F κ w x hw σ
  rw [fieldPointFrobenius_eq z w κ (s ≪≫ t), fieldPointFrobenius_eq z x κ t]
  change Ab π₁ᵉᵗ(z) ((s ≪≫ t).conjAut (fieldSourceAbsoluteGaloisHom F κ w σ)) =
    Ab π₁ᵉᵗ(z) (t.conjAut (fieldSourceAbsoluteGaloisHom E κ x τ)) ^ _
  rw [Iso.trans_conjAut, hs, map_pow, map_pow, map_pow]

end AlgebraicGeometry.FiniteEtale
