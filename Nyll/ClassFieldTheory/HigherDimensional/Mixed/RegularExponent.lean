/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Exponent
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.FieldInterpolation
public import Nyll.SchemeTheory.Morphisms.ArithmeticRegular
import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective

/-! # Testing a uniform exponent on one class on a regular arithmetic scheme -/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsDominant p]
    (hX : IsRegular X)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (φ : Classes p →+ T) (hφ : Continuous φ)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {G : Type w} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {z : Spec (.of Ω) ⟶ X} (δ : π₁ᵉᵗ(z) →ₜ* G) (hs : Function.Surjective δ)

include hX hφ hs in
/-- The Frobenius test extends from affine to regular schemes by moving
values to an affine open and using surjectivity on fundamental groups. -/
theorem nsmul_eq_zero_of_regular_frobenius_fibre (c : G) (r : ℕ)
    (hb : ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) (g : π₁ᵉᵗ(z)),
      IsFieldFrobenius z x g → δ g = c → r • φ (fieldClass p x) = 0) (a : Classes p) :
    (Nat.card G * r) • φ a = 0 := by
  obtain ⟨U, hu, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty U.toScheme := ⟨⟨_, hx⟩⟩
  have : IsAffine U.toScheme := hu
  have := isIntegral_of_isOpenImmersion U.ι
  have := p.arithmetic_noetherian
  have := isNormal_of_isRegular X hX
  have := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
  have := isNormal_of_isRegular _ (hX.restrict U)
  have : IsDominant U.ι := AlgebraicGeometry.Opens.isDominant_ι (U.isOpen.dense ⟨_, hx⟩)
  let y := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  obtain ⟨s⟩ := nonempty_fiber_iso (y ≫ U.ι) z
  let τ := pullbackQuotient δ U.ι y s
  have ht : Function.Surjective τ := hs.comp
    (s.conjAut.surjective.comp (fundamentalGroupHom_surjective_of_isOpenImmersion U.ι y))
  let M := mapClasses (U.ι ≫ p) p U.ι
  have h (b) : (Nat.card G * r) • φ (M b) = 0 := by
    refine nsmul_eq_zero_of_frobenius_fibre (U.ι ≫ p)
      ((U.ι ≫ p).arithmetic_regular_iff.mp (hX.restrict U))
      (φ.comp M) (hφ.comp (continuous_mapClasses _ _ _)) τ ht c r ?_ b
    intro E _ _ v g hg he
    unfold M
    rw [AddMonoidHom.comp_apply, mapClasses_fieldClass]
    exact hb _ _ ((hg.map U.ι).conjAut z s) he
  suffices (Nat.card G * r) • φ = 0 from DFunLike.congr_fun this a
  refine eq_of_open_fieldClass p _ (hφ.const_smul _) (p.arithmetic_regular_iff.mp hX)
    _ continuous_const U hx ?_
  intro E _ _ v hv
  let x := IsOpenImmersion.lift U.ι v (by rwa [Scheme.Opens.range_ι])
  have he : x ≫ U.ι = v := IsOpenImmersion.lift_fac _ _ _
  have hh := h (fieldClass (U.ι ≫ p) x)
  unfold M at hh
  rw [mapClasses_fieldClass, he] at hh
  exact hh

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
