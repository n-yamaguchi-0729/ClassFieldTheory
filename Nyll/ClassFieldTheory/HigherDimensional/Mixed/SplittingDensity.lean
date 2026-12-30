/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.PrimeSeries
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.CyclicDensity
public import Nyll.EtaleFundamentalGroups.Frobenius.CyclicTest
public import Nyll.SchemeTheory.Morphisms.ArithmeticFlat
public import Nyll.SchemeTheory.Morphisms.ArithmeticCurveModel
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FiniteEtaleCover

/-! # Dirichlet densities on horizontal curves -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open Filter ArithmeticDensity
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

variable {X : Scheme.{u}} [IsIntegral X] [IsNormal X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [IsDominant p] [QuasiCompact p]
    [IsSeparated p]
    (hd : topologicalKrullDim X ≤ 1)

local notation "q" X:max => (fun x : closedPoints X ↦ Nat.card (Scheme.residueField X x.val))

include p hd

/-- The unweighted series of closed points of a normal horizontal curve. -/
theorem horizontal_asymptotic : PrimeAsymptotic (q X) := by
  obtain ⟨K, _, _, j, _⟩ := p.exists_horizontal_open hd p.arithmetic_generic_nonclosed
  exact Arithmetic.prime_asymptotic K j

omit p hd in
/-- A connected cover of a normal horizontal curve is again normal and integral. -/
theorem normal_cover (W : FiniteEtale X) [ConnectedSpace W.left] :
    IsIntegral W.left ∧ IsNormal W.left := by
  have : IsNormalIntegral X := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
  have := isConnected_of_connectedSpace_left W
  exact ⟨EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale W,
    isNormal_of_etale (Y := X) W.hom⟩

omit p [IsNormal X] in
theorem dimension_cover (W : FiniteEtale X) [ConnectedSpace W.left] :
    topologicalKrullDim W.left ≤ 1 := by
  let f : W.left ⟶ X := W.hom
  have : Surjective f := IsFiniteEtale.surjective f
  exact (topologicalKrullDim_eq_of_isIntegralHom_of_surjective f).le.trans hd

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {z : Spec (.of Ω) ⟶ X}
    {G : Type v} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (δ : π₁ᵉᵗ(z) →ₜ* G) (hs : Function.Surjective δ)

include hs in
/-- For any normal subgroup, the density of closed points whose
Frobenius belongs to the subgroup is its relative cardinality. -/
theorem horizontal_splitting_density
    (a : closedPoints X → π₁ᵉᵗ(z))
    (ha : ∀ x, let := p.arithmetic_finite_residueField x
      IsFieldFrobenius z (E := X.residueField x.val) (X.fromSpecResidueField x.val) (a x))
    (H : Subgroup G) [H.Normal] : HasProportion (q X) (δ ∘ a) (H : Set G) := by
  have := p.arithmetic_jacobson
  obtain ⟨W, hW, hcard, hw⟩ := exists_splitting_cover δ hs H
  have := connectedSpace_left_of_isConnected W
  obtain ⟨_, _⟩ := normal_cover W
  let f : W.left ⟶ X := W.hom
  have : Surjective f := IsFiniteEtale.surjective f
  have hy := horizontal_asymptotic (f ≫ p) (dimension_cover hd W)
  have hf := (f ≫ p).arithmetic_finite_residueField
  have h (x : closedPoints X) := closedFibre_bound W x z hf
  have : ∀ x, Finite {y : closedPoints W.left // f.onClosedPoints y = x} := fun x ↦ (h x).1
  have hd' : 0 < H.index := H.index_pos
  have hq : ((H : Set G).ncard : ℝ) / Nat.card G = 1 / H.index := by
    change (Nat.card H : ℝ) / Nat.card G = _
    rw [← H.card_mul_index, Nat.cast_mul, div_mul_eq_div_div,
      div_self (by exact_mod_cast (Nat.card_pos (α := H)).ne')]
  unfold HasProportion
  rw [hq]
  refine (horizontal_asymptotic p hd).split hy f.onClosedPoints _ hd'
    (fun x ↦ (h x).2.trans_eq hcard) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have := p.arithmetic_finite_residueField x
    obtain ⟨b, hb⟩ := (hw _ _ (ha x)).mp hx
    obtain ⟨he, hr⟩ := split_closedFibre W x z hf b hb
    exact ⟨he.trans hcard, hr⟩
  · have := p.arithmetic_finite_residueField x
    exact nonsplit_closedFibre W x hf (fun h ↦ hx ((hw _ _ (ha x)).mpr h))

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
