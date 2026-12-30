/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.DeckMultiplicity
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DeckOverComparison
public import Nyll.SchemeTheory.Cycles.Zero.Pushforward
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ResidueTrdeg
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finsupp.SMulWithZero

/-! # Deck sums and pushforward of zero-cycles -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [ConnectedSpace X] (W : FiniteEtale X) [IsGalois W]
    [JacobsonSpace X] [JacobsonSpace W.left] [Fintype (Aut W)]

local instance : JacobsonSpace ((Functor.fromPUnit X).obj W.right : Scheme) :=
  inferInstanceAs (JacobsonSpace X)

private theorem sum_push_deck_point_apply (y z : closedPoints W.left)
    [Finite (W.left.residueField y.val)] :
    (∑ σ : Aut W, ZeroCycle.push (deckSchemeIso W σ).hom (ZeroCycle.point y)) z =
      ZeroCycle.push W.hom (ZeroCycle.point y) (W.hom.onClosedPoints z) := by
  classical
  let P (σ : Aut W) := (deckSchemeIso W σ).hom.onClosedPoints y = z
  have hs : (∑ σ : Aut W, ZeroCycle.push (deckSchemeIso W σ).hom (ZeroCycle.point y)) z =
      (Nat.card {σ // P σ} : ℤ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, sum_apply,
      Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [ZeroCycle.push_point, Stacks.Chow.residueDegree_eq_one_of_isPreimmersion,
      one_smul, ZeroCycle.point]
    simp only [Finsupp.single_apply, P, eq_comm]
  rw [hs, ZeroCycle.push_point, smul_apply, ZeroCycle.point]
  by_cases h : W.hom.onClosedPoints y = W.hom.onClosedPoints z
  · rw [h, Finsupp.single_eq_same, nsmul_one]
    have hP (σ : Aut W) : P σ ↔ (deckSchemeIso W σ).inv z.val = y.val := by
      let e := deckSchemeIso W σ
      constructor
      · intro hσ
        have he : e.hom y.val = z.val := congrArg Subtype.val hσ
        change e.inv z.val = y.val
        rw [← he, ← Scheme.Hom.comp_apply, e.hom_inv_id]
        rfl
      · intro hσ
        apply Subtype.ext
        change e.hom y.val = z.val
        change e.inv z.val = y.val at hσ
        rw [← hσ, ← Scheme.Hom.comp_apply, e.inv_hom_id]
        rfl
    let e : {σ // P σ} ≃ {σ : Aut W // σ.asIso.hom.left z.val = y.val} :=
      Equiv.subtypeEquiv (Equiv.inv _) hP
    have hc := natCard_deck_at_point W z.val y.val (congrArg Subtype.val h.symm)
    exact congrArg Nat.cast ((Nat.card_congr e).trans hc)
  · have : IsEmpty {σ // P σ} := by
      refine ⟨fun ⟨σ, hσ⟩ ↦ h ?_⟩
      dsimp only [P] at hσ
      rw [← hσ]
      apply Subtype.ext
      change W.hom y.val = ((deckSchemeIso W σ).hom ≫ W.hom) y.val
      rw [show (deckSchemeIso W σ).hom ≫ W.hom = W.hom from σ.asIso.hom.w]
    have hz : Nat.card {σ // P σ} = 0 := Nat.card_eq_zero.mpr (.inl this)
    rw [hz, Nat.cast_zero, Finsupp.single_eq_of_ne' h, smul_zero]

/-- In every fibre the sum of all deck translates repeats the coefficient
of the pushforward, including its residue-degree factor. -/
theorem sum_push_deck_apply
    (hfin : ∀ y : closedPoints W.left, Finite (W.left.residueField y.val))
    (b : ZeroCycle W.left) (z : closedPoints W.left) :
    (∑ σ : Aut W, ZeroCycle.push (deckSchemeIso W σ).hom b) z =
      ZeroCycle.push W.hom b (W.hom.onClosedPoints z) := by
  let t := ∑ σ : Aut W, ZeroCycle.push (deckSchemeIso W σ).hom
  have h : (FunLike.evalAddMonoidHom (ZeroCycle W.left) z).comp t =
      (FunLike.evalAddMonoidHom (ZeroCycle X) (W.hom.onClosedPoints z)).comp
        (ZeroCycle.push W.hom) := by
    apply ZeroCycle.hom_ext
    intro y
    have := hfin y
    change t (ZeroCycle.point y) z = ZeroCycle.push W.hom (ZeroCycle.point y) _
    dsimp only [t]
    rw [AddMonoidHom.finsetSum_apply]
    exact sum_push_deck_point_apply W y z
  have hb := DFunLike.congr_fun h b
  change t b z = ZeroCycle.push W.hom b (W.hom.onClosedPoints z) at hb
  dsimp only [t] at hb
  rwa [AddMonoidHom.finsetSum_apply] at hb

end AlgebraicGeometry.FiniteEtale
