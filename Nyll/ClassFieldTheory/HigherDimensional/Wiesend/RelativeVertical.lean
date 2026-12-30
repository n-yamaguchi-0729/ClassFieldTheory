/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeTest
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.VerticalDetection

/-! # Characteristic-primary characters of the relative tame quotient -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral


open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X R : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]
    (g : X ⟶ R) (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d]
    (hg : g ≫ d = p)

section Characters

variable {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (θ : Classes p →+ T) (hθ : Continuous θ) (h : relativeWild p g ≤ θ.ker)

include hg hθ h in
/-- On a vertical curve every point of the proper completion has
a centre on the base. This part uses no primary hypothesis. -/
theorem curveWild_le_ker_vertical {C : Scheme.{u}} (c : C ⟶ Spec (.of k))
    [IsCurve k c] [SmoothOfRelativeDimension 1 c] (i : C ⟶ X) [IsFinite i]
    (hi : i ≫ p = c) (hv : (Set.range (i ≫ g)).Subsingleton) :
    curveWild c ≤ (θ.comp (fromTest p c i hi)).ker := by
  have := smoothOfRelativeDimension_one_of_isCurve k d
  obtain ⟨D, r, j, b, _, _, _, _, rfl, hb⟩ :=
    exists_vertical_curve_completion c d (i ≫ g) (by rw [Category.assoc, hg, hi]) hv
  apply curveWild_le_of_localPrincipal r j
  · exact (isOpen_discrete {0}).preimage (hθ.comp (continuous_fromTest p _ i hi))
  intro x
  let S : RelativePlace p g := ⟨C, D, r, j, i, hi, b, hb, x⟩
  exact (relativeWild_le_iff p g _).mp h S

include hg hθ h in
/-- The residual units have order prime to the characteristic. Thus
a characteristic-primary character kills even ordinary vertical units. -/
theorem verticalUnits_of_relative (hp : ∀ a, ∃ m : ℕ, ringChar k ^ m • θ a = 0) :
    VerticalUnits p θ g := by
  have : LocallyOfFiniteType (g ≫ d) := by rw [hg]; infer_instance
  have := locallyOfFiniteType_of_comp g d
  have := LocallyOfFiniteType.jacobsonSpace d
  apply verticalUnits_of_normalizations p θ hθ g
  intro C hv
  let ψ := θ.comp (fromCurve p C)
  have hw := curveWild_le_ker_vertical p g d hg θ hθ h C.base C.inclusion C.inclusion_base hv
  rw [fromTest_inclusion] at hw
  have ho : IsOpen (ψ.ker : Set (CurveClasses C.base)) :=
    (isOpen_discrete {0}).preimage (hθ.comp (continuous_fromCurve p C))
  intro a ha
  obtain ⟨n, hn, he⟩ := (curveWild_le_iff C.base ψ.ker ho).mp hw a ha
  have h₁ : n • ψ a = 0 := (map_nsmul ψ n a).symm.trans he
  obtain ⟨m, hm⟩ := hp (fromCurve p C a)
  have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h₁) (addOrderOf_dvd_of_nsmul_eq_zero hm)
  rw [(hn.pow_right m).gcd_eq_one] at hd
  change ψ a = 0
  simpa only [one_smul] using addOrderOf_dvd_iff_nsmul_eq_zero.mp hd

end Characters

variable [IsIntegral X] (z : Spec (.of Ω) ⟶ X)

include hg in
theorem verticalTarget_relative : VerticalTarget p z g (toRelative p g z) := by
  intro χ hp hc
  let : TopologicalSpace (AddCircle (1 : ℚ)) := ⊥
  have : DiscreteTopology (AddCircle (1 : ℚ)) := ⟨rfl⟩
  apply verticalUnits_of_relative p g d hg _
    ((hc.comp (toRelative p g z).continuous).comp (continuous_reciprocity p z))
  · intro a ha
    have he : (relativeQuotient p g) a = 0 := (QuotientAddGroup.eq_zero_iff a).mpr ha
    change χ (relativeReciprocity p g z (relativeQuotient p g a)) = 0
    rw [he, map_zero, map_zero]
  · exact fun a => hp (relativeReciprocity p g z (relativeQuotient p g a))

end HigherDimensionalClassFieldTheory.Wiesend
