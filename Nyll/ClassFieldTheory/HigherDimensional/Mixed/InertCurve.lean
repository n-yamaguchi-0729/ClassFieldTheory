/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.AlgebraicPoint
public import Nyll.EtaleFundamentalGroups.Arithmetic.DeckPoint
public import Nyll.EtaleFundamentalGroups.Frobenius.QuotientTest
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointAutomorphism

/-! # Inert horizontal curves on normal arithmetic schemes -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

variable {X : Scheme.{u}} [IsIntegral X] [IsNormal X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [IsDominant p]

/-- Hilbert irreducibility with an open condition, expressed on the
normalization of a closed horizontal curve of the original scheme. -/
theorem exists_inert_cover (W : FiniteEtale X) [IsGalois W]
    (U : X.Opens) (hu : Nonempty U.toScheme) :
    ∃ C : ClosedCurve p, C.inclusion (genericPoint _) ∈ U ∧
      ¬ IsClosed ({C.base (genericPoint _)} : Set (Spec (.of (ULift.{u} ℤ)))) ∧
      IsConnected ((pullback C.inclusion).obj W) := by
  let K := ULift.{u} ℚ
  let e : K ≃+* ℚ := ULift.ringEquiv
  have : CharZero K := e.toRingHom.charZero
  have : Algebra.IsAlgebraic ℚ K :=
    Algebra.IsAlgebraic.of_injective e.toRingHom.toRatAlgHom e.injective
  let Ω := AlgebraicClosure K
  have : IsScalarTower ℚ K Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  have : IsAlgClosure ℚ Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨v, hv, h⟩ := EtaleFundamentalGroups.exists_deck_point p Ω W U hu
  obtain ⟨C, w, hw, hc, hn, hl⟩ := exists_algebraic_branch p (v ≫ W.hom)
  refine ⟨C, by rw [hc]; exact hv ⟨_, rfl⟩, hn,
    isConnected_of_deck_conjugacy C.inclusion W w v hw.symm (fun σ ↦ ?_)⟩
  obtain ⟨τ, ht⟩ := h σ
  refine ⟨τ.toRingEquiv, hl _ ?_, ht.symm⟩
  rw [← Category.assoc, ← ht, Category.assoc,
    show σ.asIso.hom.left ≫ W.hom = W.hom from σ.asIso.hom.w]

/-- A horizontal curve can detect a prescribed finite quotient,
independently of basepoint and transport. -/
theorem exists_inert_horizontal {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {z : Spec (.of Ω) ⟶ X} {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (δ : π₁ᵉᵗ(z) →ₜ* G) (hs : Function.Surjective δ)
    (U : X.Opens) (hu : Nonempty U.toScheme) :
    ∃ C : ClosedCurve p, C.inclusion (genericPoint _) ∈ U ∧
      ¬ IsClosed ({C.base (genericPoint _)} : Set (Spec (.of (ULift.{u} ℤ)))) ∧
      ∀ {L : Type u} [Field L] [IsSepClosed L] (w : Spec (.of L) ⟶ C.normalized)
        (s : fiber (w ≫ C.inclusion) ≅ fiber z),
        Function.Surjective (pullbackQuotient δ C.inclusion w s) := by
  obtain ⟨W, _, h⟩ := exists_galois_quotient_test δ hs
  obtain ⟨C, hc, hn, hi⟩ := exists_inert_cover p W U hu
  exact ⟨C, hc, hn, h C.inclusion hi⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
