/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.MarkedPoint
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.InertCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Factorization

/-! # Inert horizontal curves through finitely many closed points -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

variable {X : Scheme.{u}}

/-- A normalized closed curve is determined by its generic image. -/
theorem ClosedCurve.eq_of_generic {p : X ⟶ Spec (.of (ULift.{u} ℤ))}
    [LocallyOfFiniteType p] (C D : ClosedCurve p)
    (h : C.inclusion (genericPoint _) = D.inclusion (genericPoint _)) : C = D := by
  have he (E : ClosedCurve p) : Set.range E.inclusion =
      closure {E.inclusion (genericPoint _)} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ((genericPoint_specializes x).map E.inclusion.continuous).mem_closure
    · exact closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
        E.inclusion.isClosedMap.isClosed_range
  apply support_injective
  apply SetLike.ext'
  rw [← C.range_inclusion, ← D.range_inclusion, he, he, h]

variable [IsIntegral X] [IsAffine X] [IsNormal X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsDominant p]
    (hr : ∀ x : closedPoints X, IsRegularLocalRing (X.presheaf.stalk x.val))
    (s : Set (closedPoints X)) [Finite s]

include hr

/-- Marked Hilbert irreducibility on an affine regular arithmetic scheme.
No ramification or residue extensions are imposed on the marked points. -/
theorem exists_marked_inert_cover (W : FiniteEtale X) [IsGalois W] :
    ∃ C : ClosedCurve p,
      ¬ IsClosed ({C.base (genericPoint _)} : Set (Spec (.of (ULift.{u} ℤ)))) ∧
      IsConnected ((pullback C.inclusion).obj W) ∧
      ∀ j : s, ∃ b : Spec (X.residueField j.val.val) ⟶ C.normalized,
        b ≫ C.inclusion = X.fromSpecResidueField j.val.val := by
  cases isEmpty_or_nonempty s with
  | inl he =>
    obtain ⟨C, -, hn, hi⟩ := exists_inert_cover p W ⊤ ⟨⟨genericPoint X, trivial⟩⟩
    exact ⟨C, hn, hi, fun j ↦ isEmptyElim j⟩
  | inr h =>
    obtain ⟨j₀⟩ := h
    let K := ULift.{u} ℚ
    let e : K ≃+* ℚ := ULift.ringEquiv
    have : CharZero K := e.toRingHom.charZero
    have : Algebra.IsAlgebraic ℚ K :=
      Algebra.IsAlgebraic.of_injective e.toRingHom.toRatAlgHom e.injective
    let Ω := AlgebraicClosure K
    have : IsScalarTower ℚ K Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
    have : IsAlgClosure ℚ Ω := ⟨inferInstance, inferInstance⟩
    obtain ⟨v, hv, h⟩ := exists_marked_deck_point p hr s j₀ Ω W
    obtain ⟨C, w, hw, hc, hn, hl⟩ := exists_algebraic_branch p (v ≫ W.hom)
    refine ⟨C, hn, isConnected_of_deck_conjugacy C.inclusion W w v hw.symm (fun σ ↦ ?_),
      fun j ↦ ?_⟩
    · obtain ⟨τ, ht⟩ := h σ
      refine ⟨τ.toRingEquiv, hl _ ?_, ht.symm⟩
      rw [← Category.assoc, ← ht, Category.assoc,
        show σ.asIso.hom.left ≫ W.hom = W.hom from σ.asIso.hom.w]
    · obtain ⟨D, b, hb, hd⟩ := hv j
      obtain rfl := C.eq_of_generic D (hc.trans hd.symm)
      exact ⟨b, hb⟩

/-- One horizontal normalization simultaneously detects a given finite
quotient and admits rational lifts of all prescribed closed points. -/
theorem exists_marked_inert_horizontal {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {z : Spec (.of Ω) ⟶ X} {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (δ : π₁ᵉᵗ(z) →ₜ* G) (hs : Function.Surjective δ) :
    ∃ C : ClosedCurve p,
      ¬ IsClosed ({C.base (genericPoint _)} : Set (Spec (.of (ULift.{u} ℤ)))) ∧
      (∀ {L : Type u} [Field L] [IsSepClosed L] (w : Spec (.of L) ⟶ C.normalized)
        (t : fiber (w ≫ C.inclusion) ≅ fiber z),
        Function.Surjective (pullbackQuotient δ C.inclusion w t)) ∧
      ∀ j : s, ∃ b : Spec (X.residueField j.val.val) ⟶ C.normalized,
        b ≫ C.inclusion = X.fromSpecResidueField j.val.val := by
  obtain ⟨W, _, h⟩ := exists_galois_quotient_test δ hs
  obtain ⟨C, hn, hi, hx⟩ := exists_marked_inert_cover p hr s W
  exact ⟨C, hn, h C.inclusion hi, hx⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
