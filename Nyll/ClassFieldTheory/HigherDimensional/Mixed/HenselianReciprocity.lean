/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianOpen
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ArithmeticReciprocity

/-! # Henselian reciprocity and open subgroups of the abelian fundamental group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (z : Spec (.of Ω) ⟶ X)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "B" => Additive Π

/-- Reciprocity on the henselian presentation, with arithmetic Frobenius. -/
def henselianReciprocity : HenselianClasses p →+ B :=
  (reciprocity p z).comp (henselianInclusion p)

local notation "ρ" => henselianReciprocity p z

theorem continuous_henselianReciprocity : Continuous ρ :=
  (continuous_reciprocity p z).comp (continuous_henselianInclusion p)

@[simp]
theorem henselianReciprocity_cycles (d : ZeroCycle X) :
    ρ (henselianCycles p d) = artin p z d := by
  rw [henselianReciprocity, AddMonoidHom.comp_apply, henselianInclusion_cycles, reciprocity_cycles]

@[simp]
theorem henselianReciprocity_point (x : closedPoints X) :
    let := p.arithmetic_finite_residueField x
    ρ (henselianCycles p (ZeroCycle.point x)) = Additive.ofMul (closedPointFrobenius z x) := by
  intro
  rw [henselianReciprocity_cycles, artin_point]

namespace ArithmeticSequence

variable {p z} (h : ArithmeticSequence p z)

include h in
theorem dense_henselianReciprocity : DenseRange ρ :=
  h.surjective.denseRange.comp (dense_henselianInclusion p) (continuous_reciprocity p z)

/-- Pullback by reciprocity identifies the ordered sets of open subgroups. -/
def reciprocityOpenEquiv (h : ArithmeticSequence p z) :
    OpenAddSubgroup B ≃o OpenAddSubgroup (Classes p) :=
  openOrderIsoOfDense (reciprocity p z) (continuous_reciprocity p z)
    h.surjective.denseRange fun U => (h.corresponds U).1.exists

/-- Passing through the henselian presentation preserves the open correspondence. -/
def henselianGaloisEquiv (h : ArithmeticSequence p z) :
    OpenAddSubgroup B ≃o OpenAddSubgroup (HenselianClasses p) :=
  h.reciprocityOpenEquiv.trans (henselianOpenEquiv p)

@[simp]
theorem mem_henselianGaloisEquiv (V : OpenAddSubgroup B) (a : HenselianClasses p) :
    a ∈ h.henselianGaloisEquiv V ↔ ρ a ∈ V := Iff.rfl

@[simp]
theorem mem_henselianGaloisEquiv_symm (U : OpenAddSubgroup (HenselianClasses p))
    (a : HenselianClasses p) :
    ρ a ∈ h.henselianGaloisEquiv.symm U ↔ a ∈ U := by
  rw [← h.mem_henselianGaloisEquiv, OrderIso.apply_symm_apply]

include h in
theorem henselian_corresponds (U : OpenAddSubgroup (HenselianClasses p)) :
    Corresponds ρ U.toAddSubgroup := by
  have : CompactSpace B := inferInstanceAs (CompactSpace Π)
  exact corresponds_of_dense ρ _ h.dense_henselianReciprocity
    ⟨h.henselianGaloisEquiv.symm U, AddSubgroup.ext (h.mem_henselianGaloisEquiv_symm U)⟩

/-- Explicit identification of the quotient attached to an arbitrary
open henselian subgroup with its Galois quotient. -/
def henselianGaloisQuotient (h : ArithmeticSequence p z)
    (U : OpenAddSubgroup (HenselianClasses p)) :
    (HenselianClasses p ⧸ U.toAddSubgroup) ≃ₜ+
      (B ⧸ (h.henselianGaloisEquiv.symm U).toAddSubgroup) :=
  ProCGroups.denseOpenQuotientAddEquiv ρ (continuous_henselianReciprocity p z)
    h.dense_henselianReciprocity U.toAddSubgroup (h.henselianGaloisEquiv.symm U)
    (AddSubgroup.ext (h.mem_henselianGaloisEquiv_symm U))

@[simp]
theorem henselianGaloisQuotient_mk (U : OpenAddSubgroup (HenselianClasses p))
    (a : HenselianClasses p) :
    h.henselianGaloisQuotient U (QuotientAddGroup.mk' U.toAddSubgroup a) =
      QuotientAddGroup.mk' (h.henselianGaloisEquiv.symm U).toAddSubgroup (ρ a) := rfl

end ArithmeticSequence

/-- The finiteness input for Kerz §10. It applies to every continuous
discrete quotient, with no prior bound on its exponent or order. -/
theorem finite_henselian_quotient [IsDominant p] (hX : IsRegular X)
    {D : Type*} [AddCommGroup D] [TopologicalSpace D] [DiscreteTopology D]
    (q : HenselianClasses p →+ D) (hc : Continuous q) (hs : Function.Surjective q) :
    Finite D := by
  let z := X.algClosedPointHom (Classical.arbitrary X)
  let U : OpenAddSubgroup (HenselianClasses p) := ⟨q.ker, (isOpen_discrete {0}).preimage hc⟩
  have h := arithmeticSequence_of_dominant p hX z
  have : Finite (HenselianClasses p ⧸ q.ker) := (h.henselian_corresponds U).2
  exact Finite.of_surjective _ (QuotientAddGroup.quotientKerEquivOfSurjective q hs).surjective

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
