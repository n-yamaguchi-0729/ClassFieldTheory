/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataBounded
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveExponent
public import Nyll.SchemeTheory.Morphisms.ArithmeticInversion

/-! # Kerz–Schmidt 3.3(2). Tameness after inverting a common exponent -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

namespace CoveringData

/-- The curve quotients have common exponent dividing `n`. No bound
is imposed on the point quotients at singular points. -/
def HasCurveExponent (A : CoveringData p) (n : ℕ) : Prop :=
  ∀ (C : ClosedCurve p) (γ : π₁ᵉᵗ(C.model.generic)), γ ^ n ∈ A.curve C

variable {A : CoveringData p} {n : ℕ}

omit [LocallyOfFiniteType p] in
theorem IsBounded.exists_curveExponent (h : A.IsBounded) :
    ∃ n : ℕ, n ≠ 0 ∧ A.HasCurveExponent n := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B.factorial, Nat.factorial_ne_zero B, fun C γ => ?_⟩
  let N := (A.curve C).toSubgroup
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨b, hb⟩ := Nat.dvd_factorial (Subgroup.index_pos (H := N)) (hB C)
  rw [hb, pow_mul]
  exact N.pow_mem (N.pow_index_mem γ) b

/-- Quasi-finiteness ensures that the test curve is not contracted. -/
theorem HasCurveExponent.test (h : A.HasCurveExponent n) [IsIntegral T]
    (m : CurveModel T) (i : T ⟶ X) [LocallyOfFiniteType i] [QuasiCompact i]
    [LocallyQuasiFinite i] :
    (A.points.rule.pull i).Exponent n := by
  obtain ⟨C, j, _, _, he⟩ := exists_normalized_closure m p i
  rw [← he, ← SplittingRule.pull_comp]
  apply SplittingRule.Exponent.pull
  exact (SplittingRule.Fits.exponent_iff (A.fits_curve C)
    (dense_fieldFrobeniusElements_normal C.base _) n).mpr (h C)

variable [IsIntegral X] [IsDominant p]

/-- Remark 3.3(2) actually holds for arbitrary finite curve quotients
of uniformly bounded exponent, including noncommutative ones. -/
theorem HasCurveExponent.tameOverCurve (h : A.HasCurveExponent n) (hn : n ≠ 0) :
    TameOverCurve A.points.rule := by
  let S := Spec (CommRingCat.of (ULift.{u} ℤ))
  obtain ⟨U, hU, ha, hu⟩ := Scheme.Hom.exists_affine_inverting (𝟙 S) hn
  have : Nonempty U.toScheme := ⟨⟨_, hU⟩⟩
  have : IsAffine U.toScheme := ha
  have := isIntegral_of_isOpenImmersion U.ι
  obtain ⟨K, _, _, j, _⟩ := hasNumberModel_integer.{u}
  have hm : HasNumberModel U.toScheme := ⟨K, inferInstance, inferInstance, U.ι ≫ j, inferInstance⟩
  obtain ⟨V, hV, hv, _⟩ := p.exists_smooth_arithmetic_open
  have : Nonempty V.toScheme := ⟨⟨_, hV⟩⟩
  have : IsAffine V.toScheme := hv
  have := isIntegral_of_isOpenImmersion V.ι
  have : IsDominant V.ι := V.ι.isDominant_of_isOpenImmersion
  let f := V.ι ≫ p
  let W := f ⁻¹ᵁ U
  have hw : genericPoint V.toScheme ∈ W := by
    change f (genericPoint _) ∈ U
    rw [genericPoint_eq_of_isDominant f]
    exact hU
  have : Nonempty W.toScheme := ⟨⟨_, hw⟩⟩
  have := isIntegral_of_isOpenImmersion W.ι
  have := p.arithmetic_noetherian
  have : Smooth (f ∣_ U) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict f U).flip inferInstance
  apply TameOverCurve.horizontal (W.ι ≫ V.ι) U.ι hm (f ∣_ U)
  intro C N hN
  apply CurveModel.tameStabilizer_of_exponent _ _ _ hu
  apply (SplittingRule.Fits.exponent_iff hN
    (dense_fieldFrobeniusElements_normal C.base _) n).mp
  exact h.test C.model _

/-- In particular a uniform order bound on just the curve quotients suffices. -/
theorem IsBounded.tameOverCurve (h : A.IsBounded) : TameOverCurve A.points.rule := by
  obtain ⟨_, hn, he⟩ := h.exists_curveExponent
  exact he.tameOverCurve hn

end CoveringData

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
