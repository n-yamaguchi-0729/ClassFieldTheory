/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.DivisorClass
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ClosedPoints

/-! # The zero cycles on an open of a number ring -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]

local notation "U" => places K (Set.range j)
local notation "D" => Subgroup.connectedComponentOfOne (Classes K U)
local notation "p" => genericSource K j

/-- The divisor coordinates are the genuine zero cycles on the open. -/
def cycleEquiv : ZeroCycle X ≃+ Additive (Divisors K U) :=
  (Finsupp.domCongr (primeEquiv K j).symm).trans
    ((divisorEquiv K U).symm.toAdditiveRight)

omit [IsIntegral X] in
theorem cycleEquiv_point (v : U) :
    cycleEquiv K j (ZeroCycle.point (primePoint K j v)) =
      Additive.ofMul (primeDivisor K U v) := by
  have h : (primeEquiv K j).symm (primePoint K j v) = v :=
    (primeEquiv K j).symm_apply_apply v
  change Additive.ofMul ((divisorEquiv K U).symm (Multiplicative.ofAdd
    (Finsupp.equivMapDomain (primeEquiv K j).symm (Finsupp.single (primePoint K j v) 1)))) = _
  rw [Finsupp.equivMapDomain_single, h]
  rfl

/-- Map actual zero cycles into the arithmetic Wiesend group. -/
def cycles : ZeroCycle X →+ Additive (Classes K U) :=
  (divisorClass K U (finite_missing_places K j)).toAdditive.comp
    (cycleEquiv K j).toAddMonoidHom

theorem cycles_prime (v : U) :
    cycles K j (ZeroCycle.point (primePoint K j v)) =
      Additive.ofMul (fromIdele K U (IdeleGroup.finitePrimeIdele v.val)) := by
  change (divisorClass K U (finite_missing_places K j)).toAdditive (cycleEquiv K j _) = _
  rw [cycleEquiv_point]
  exact congrArg Additive.ofMul (divisorClass_prime K U (finite_missing_places K j) v)

theorem cycles_dense : DenseRange (cycles K j) := by
  intro y
  refine closure_mono ?_ (divisorClass_dense K U (finite_missing_places K j) y.toMul)
  rintro _ ⟨d, rfl⟩
  obtain ⟨a, he⟩ := (cycleEquiv K j).surjective (Additive.ofMul d)
  refine ⟨a, ?_⟩
  exact congrArg (divisorClass K U (finite_missing_places K j)).toAdditive he

/-- Continuous maps into a Hausdorff group are determined by the closed points. -/
theorem continuous_hom_ext {B : Type*} [AddCommGroup B] [TopologicalSpace B] [T2Space B]
    {φ ψ : Additive (Classes K U) →+ B} (hφ : Continuous φ) (hψ : Continuous ψ)
    (he : ∀ x, φ (cycles K j (ZeroCycle.point x)) = ψ (cycles K j (ZeroCycle.point x))) :
    φ = ψ := by
  have h : φ.comp (cycles K j) = ψ.comp (cycles K j) := ZeroCycle.hom_ext he
  exact DFunLike.coe_injective ((cycles_dense K j).equalizer hφ hψ (congrArg DFunLike.coe h))

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
