/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormClassification

/-! # Bloch–Kato–Saito reciprocity over the integers -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}}

section Finiteness

variable [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsDominant p]

/-- No properness hypothesis is needed for finiteness in the regular flat case. -/
theorem finite_integerChowZero (hX : IsRegular X) : Finite (IntegerChowZero p) := by
  have := finite_quotient_of_isOpen p hX (boundary p) (isOpen_boundary p)
  exact Finite.of_surjective _ (chowEquiv p).surjective

end Finiteness

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper p] (hX : IsRegular X)
    (z : Spec (.of Ω) ⟶ X)

section Integral

variable [IsIntegral X] [IsDominant p]

/-- The arithmetic form of the Kato–Saito isomorphism, with the
real-split quotient taken on the étale side. -/
def arithmeticChowEquiv : IntegerChowZero p ≃+ RealSplitAbelian z :=
  AddEquiv.ofBijective _ (arithmeticSequence_of_dominant p hX z).chowReciprocity_bijective

@[simp]
theorem arithmeticChowEquiv_apply (a : IntegerChowZero p) :
    arithmeticChowEquiv p hX z a = chowReciprocity p z a := rfl

local notation "q" => QuotientAddGroup.mk' (realInertia z)

@[simp]
theorem arithmeticChowEquiv_symm_reciprocity (a : Classes p) :
    (arithmeticChowEquiv p hX z).symm (q (reciprocity p z a)) = toChowZero p a :=
  (arithmeticChowEquiv p hX z).symm_apply_eq.mpr (chowReciprocity_toChowZero p z a).symm

@[simp]
theorem arithmeticChowEquiv_symm_artin (d : ZeroCycle X) :
    (arithmeticChowEquiv p hX z).symm (q (artin p z d)) = IntegerChowZero.classOf p d :=
  (arithmeticChowEquiv p hX z).symm_apply_eq.mpr (chowReciprocity_classOf p z d).symm

theorem arithmeticChowEquiv_symm_frobenius (x : closedPoints X) :
    let := p.arithmetic_finite_residueField x
    (arithmeticChowEquiv p hX z).symm (q (Additive.ofMul (closedPointFrobenius z x))) =
      IntegerChowZero.classOf p (ZeroCycle.point x) :=
  (arithmeticChowEquiv p hX z).symm_apply_eq.mpr (chowReciprocity_point p z x).symm

end Integral

/-- **Kerz–Schmidt, Theorem 9.2**, flat case. The cycle map descends
uniquely and induces an isomorphism between finite groups. -/
theorem arithmetic_kato_saito [ConnectedSpace X] [Flat p] :
    letI := integral_of_connected_regular hX
    Finite (IntegerChowZero p) ∧ Finite (RealSplitAbelian z) ∧
    Function.Bijective (chowReciprocity p z) ∧
    ∃! θ : IntegerChowZero p →+ RealSplitAbelian z,
      ∀ d, θ (IntegerChowZero.classOf p d) =
        QuotientAddGroup.mk' (realInertia z) (artin p z d) := by
  have := integral_of_connected_regular hX
  have := p.arithmetic_dominant
  have hf := finite_integerChowZero p hX
  have hb := (arithmetic_reciprocity p hX z).chowReciprocity_bijective
  exact ⟨hf, Finite.of_surjective _ hb.2, hb, chowReciprocity p z,
    chowReciprocity_classOf p z, chowReciprocity_unique p z⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
