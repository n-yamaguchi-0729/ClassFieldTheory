/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianArithmetic
public import
  Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAlgebraicClosureDegree
public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteInteger

/-! # Profinite degree of the arithmetic projection -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (z : Spec (.of Ω) ⟶ X)

local notation "κ" => AlgebraicClosure k

/-- Arithmetic powers inside the absolute Galois group, indexed by signed integers. -/
def frobeniusPowers (k : Type u) [Field k] [Finite k] :
    Multiplicative ℤ →* Gal(AlgebraicClosure k/k) :=
  let := Fintype.ofFinite k
  zpowersHom _ (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))

/-- The profinite degree of the arithmetic part of an abelianized loop. -/
def profiniteDegree :
    TopologicalAbelianization π₁ᵉᵗ(z) →ₜ* Multiplicative ZHat :=
  let := Fintype.ofFinite k
  (residueAbsoluteDegreeIn k κ).comp (abelianArithmetic k κ p z)

/-- Integer Frobenius powers have their original signed degree. -/
theorem frobeniusPowers_degree (n : ℤ) :
    let := Fintype.ofFinite k
    (residueAbsoluteDegreeIn k κ (frobeniusPowers k (Multiplicative.ofAdd n))).toAdd =
      (n : ZHat) := by
  intro fin
  change (residueAbsoluteDegreeIn k κ (FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ n)).toAdd = _
  rw [map_zpow, residueAbsoluteDegreeIn_frobenius, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one]

/-- Detect integer arithmetic degrees on the original absolute Galois group. -/
theorem profiniteDegree_eq_intCast (g : TopologicalAbelianization π₁ᵉᵗ(z)) (n : ℤ) :
    (profiniteDegree p z g).toAdd = (n : ZHat) ↔
      abelianArithmetic k κ p z g = frobeniusPowers k (Multiplicative.ofAdd n) := by
  let := Fintype.ofFinite k
  have hi : Function.Injective (residueAbsoluteDegreeIn k κ) :=
    (residueAbsoluteFrobeniusEquivIn k κ).symm.injective
  rw [← frobeniusPowers_degree (k := k) n]
  exact (Multiplicative.toAdd.injective.comp hi).eq_iff

end HigherDimensionalClassFieldTheory
