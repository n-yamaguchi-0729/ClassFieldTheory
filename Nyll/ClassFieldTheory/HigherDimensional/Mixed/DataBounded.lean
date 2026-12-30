/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedArithmetic
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedGeometricInduction
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedTameFibres
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataAbelian

/-! # Kerz–Schmidt 3.5 and 3.6. Effectivity and trivialization

In the abelian case the stronger Theorem 5.1 dispenses with the exponent
bound. In the other case a bound on the orders on normalized closed
curves suffices. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

attribute [local instance] IsVariety.toIsIntegral

variable {X : Scheme.{u}} {p : X ⟶ Spec (.of (ULift.{u} ℤ))}
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {D : SplittingRule X} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

section Integral

variable [IsIntegral X] {B : ℕ}

/-- For bounded data, tameness relative to the base curve suffices.
No abelianness is required of any quotient. -/
theorem BoundedDatum.realizable_of_tame_fibration (h : BoundedDatum p D B)
    {k : Type u} [Field k] [Finite k] {R : Scheme.{u}}
    (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d]
    (g : X ⟶ R) [Smooth g] [QuasiCompact g] [IsSeparated g]
    (ht : TameDatumOver (g ≫ d) g D) : D.Realizable := by
  have := LocallyOfFiniteType.jacobsonSpace d
  let t := specULiftZIsTerminal.from (Spec (.of k))
  have : IsFinite t := isFinite_fieldPoint (𝟙 _) t
  have H : BoundedDatum (g ≫ d ≫ t) D B := by
    simpa only [SplittingRule.pull_id] using h.pull (g ≫ d ≫ t) (𝟙 X)
  have hu : IsUnit ((ordCompl[ringChar k] B.factorial : ℕ) : k) := by
    rw [isUnit_iff_ne_zero, Ne, ringChar.spec]
    exact Nat.not_dvd_ordCompl (CharP.prime_ringChar k) (Nat.factorial_ne_zero _)
  exact H.realizable_over_smooth_base t d
    (.inr (smoothOfRelativeDimension_one_of_isCurve k d)) hu g
    (h.inertiaFibres_of_tame (g ≫ d) g d rfl ht)

/-- The nonabelian bounded case of **Kerz–Schmidt 3.5**. -/
theorem BoundedDatum.realizable (h : BoundedDatum p D B) (hX : IsRegular X)
    (ht : Flat p ∨ TameOverCurve D) : D.Realizable := by
  by_cases hd : IsDominant p
  · exact h.realizable_of_dominant hX
  obtain ⟨Y, R, _, i, _, k, _, _, d, _, _, g, _, _, _, he⟩ :=
    (ht.resolve_left fun _ => hd p.arithmetic_dominant).cases_of_not_dominant hd
  let t := specULiftZIsTerminal.from (Spec (.of k))
  have : IsFinite t := isFinite_fieldPoint (𝟙 _) t
  exact h.toIsCoveringDatum.of_realizable_pull hX i
    ((h.pull (g ≫ d ≫ t) i).realizable_of_tame_fibration d g he)

end Integral

variable [ConnectedSpace X] (A : CoveringData p)

/-- **Kerz–Schmidt 3.5**, using Theorem 5.1 for the abelian alternative.
The unique subgroup recovers both the curve and the point subgroups. -/
theorem CoveringData.realization (hX : IsRegular X) (ht : Flat p ∨ TameOverCurve A.points.rule)
    (h : A.IsBounded ∨ A.IsAbelian) (z : Spec (.of Ω) ⟶ X) :
    letI := integral_of_connected_regular hX
    ∃! N : OpenNormalSubgroup π₁ᵉᵗ(z), A.Realizes N := by
  have := integral_of_connected_regular hX
  have := isNormal_of_isRegular X hX
  have he : A.points.rule.Realizable := by
    rcases h with hb | ha
    · obtain ⟨n, hn⟩ := (A.isBounded_iff hX).mp hb
      exact hn.realizable hX ht
    exact (A.isAbelian_iff.mp ha).realizable hX ht
  obtain ⟨N, hN⟩ := he _ z
  have hr := (A.realizes_iff_fits N).mpr hN
  exact ⟨N, hr, fun M hm => A.unique M N hm hr⟩

/-- **Kerz–Schmidt 3.6**. The trivializing map can be taken to be
a connected finite étale Galois cover. -/
theorem CoveringData.galois_trivialization (hX : IsRegular X)
    (ht : Flat p ∨ TameOverCurve A.points.rule) (h : A.IsBounded ∨ A.IsAbelian) :
    ∃ (W : FiniteEtale X), IsGalois W ∧ (A.points.rule.pull W.hom).Trivial := by
  have := integral_of_connected_regular hX
  have := isNormal_of_isRegular X hX
  let z := X.algClosedPointHom (Classical.arbitrary X)
  obtain ⟨N, hn, -⟩ := A.realization hX ht h z
  obtain ⟨W, _, he⟩ := A.exists_galois_cover z hn
  refine ⟨W, inferInstance, ?_⟩
  intro E _ _ x
  exact (he (x ≫ W.hom)).mpr ⟨x, rfl⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
