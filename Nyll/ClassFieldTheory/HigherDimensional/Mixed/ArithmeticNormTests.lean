/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ArithmeticComponents
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleConductors

/-! # Arithmetic norm tests and the finite Artin map of a connected cover -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

variable {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsDominant p]
    (hX : IsRegular X)

variable {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (z : Spec (.of Ω) ⟶ X) (W : FiniteEtale X) [ConnectedSpace W.left]
    (y : Spec (.of L) ⟶ W.left)

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "N" => normSubgroup p W
local notation "uπ" => abelianFundamentalGroupHom (X := W.left) (Y := X) y W.hom z
local notation "R" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom uπ)
local notation "σ" => CycleFamily.coverArtin (p := p) z W y

include hX

/-- A cycle is a norm exactly when its Artin image comes from upstairs. -/
theorem cycles_mem_normSubgroup_iff (a : ZeroCycle X) :
    cycles p a ∈ N ↔ (artin p z a).toMul ∈ R := by
  rw [mem_normSubgroup_iff p hX z W y, reciprocity_cycles]

theorem point_mem_normSubgroup_iff_range (x : closedPoints X) :
    cycles p (ZeroCycle.point x) ∈ N ↔
      (let := p.arithmetic_finite_residueField x
       closedPointFrobenius z x ∈ R) := by
  have := p.arithmetic_finite_residueField x
  rw [cycles_mem_normSubgroup_iff p hX z W y, artin_point]
  rfl

theorem fieldClass_mem_normSubgroup_iff_range {E : Type u} [Field E] [Finite E]
    (x : Spec (.of E) ⟶ X) :
    fieldClass p x ∈ N ↔ fieldPointFrobenius z x ∈ R := by
  rw [mem_normSubgroup_iff p hX z W y, reciprocity_fieldClass]
  rfl

/-- The norm quotient for the given geometric points. This applies also to
non-Galois covers, in which case the target sees the maximal abelian subcover. -/
def normQuotientEquiv : (Classes p ⧸ N) ≃+ Additive (G ⧸ R) :=
  (normSubgroup_quotient p hX z W y).choose

@[simp]
theorem normQuotientEquiv_mk (a : Classes p) :
    normQuotientEquiv p hX z W y (QuotientAddGroup.mk a) =
      Additive.ofMul (QuotientGroup.mk' R (reciprocity p z a).toMul) :=
  (normSubgroup_quotient p hX z W y).choose_spec a

theorem normQuotientEquiv_cycles (a : ZeroCycle X) :
    normQuotientEquiv p hX z W y (QuotientAddGroup.mk (cycles p a)) = σ a := by
  rw [normQuotientEquiv_mk, reciprocity_cycles]
  rfl

@[simp]
theorem normQuotientEquiv_symm_coverArtin (a : ZeroCycle X) :
    (normQuotientEquiv p hX z W y).symm (σ a) = QuotientAddGroup.mk (cycles p a) :=
  (normQuotientEquiv p hX z W y).symm_apply_eq.mpr
    (normQuotientEquiv_cycles p hX z W y a).symm

/-- Equality in the finite Artin quotient is a congruence modulo actual norms. -/
theorem coverArtin_eq_iff (a b : ZeroCycle X) :
    σ a = σ b ↔ cycles p (a - b) ∈ N := by
  rw [← sub_eq_zero, ← map_sub, ← AddMonoidHom.mem_ker,
    CycleFamily.coverArtin_ker hX z W y]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
