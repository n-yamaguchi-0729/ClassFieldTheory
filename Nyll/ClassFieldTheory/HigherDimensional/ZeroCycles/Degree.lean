/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.ZeroCycles.Artin
public import Nyll.EtaleFundamentalGroups.Frobenius.Arithmetic
public import Nyll.SchemeTheory.Cycles.Zero.Degree

/-! # Compatibility of reciprocity with the degree of zero-cycles -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (z : Spec (.of Ω) ⟶ X)

/-- On arbitrary integral cycles the projection to the constant field
is the signed degree power of arithmetic Frobenius. -/
theorem artin_degree (κ : Type u) [Field κ] [Algebra k κ] [IsSepClosure k κ]
    [IsSepClosed κ] (a : ZeroCycle X) :
    let := Fintype.ofFinite k
    abelianArithmetic k κ p z (artin p z a).toMul =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ ZeroCycle.degree p a := by
  intro fin
  let : CommGroup Gal(κ/k) :=
    { (inferInstance : Group Gal(κ/k)) with
      mul_comm := GaloisCohomology.galois_mul_comm_of_finite_base k κ }
  let φ := MonoidHom.toAdditive (abelianArithmetic k κ p z).toMonoidHom
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k κ
  have he : φ.comp (artin p z) =
      (zmultiplesHom _ (Additive.ofMul σ)).comp (ZeroCycle.degree p) := by
    apply ZeroCycle.hom_ext
    intro x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ZeroCycle.degree_point,
      zmultiplesHom_apply, ← ofMul_zpow, zpow_natCast, artin_point]
    exact congrArg Additive.ofMul (abelianArithmetic_closedPointFrobenius κ p z x)
  exact congrArg Additive.toMul (DFunLike.congr_fun he a)

/-- A degree-zero cycle lands in the kernel of the arithmetic map. -/
theorem artin_mem_ker (κ : Type u) [Field κ] [Algebra k κ] [IsSepClosure k κ]
    [IsSepClosed κ] {a : ZeroCycle X} (h : ZeroCycle.degree p a = 0) :
    (artin p z a).toMul ∈ (abelianArithmetic k κ p z).toMonoidHom.ker := by
  change abelianArithmetic k κ p z _ = 1
  rw [artin_degree, h, zpow_zero]

end HigherDimensionalClassFieldTheory
