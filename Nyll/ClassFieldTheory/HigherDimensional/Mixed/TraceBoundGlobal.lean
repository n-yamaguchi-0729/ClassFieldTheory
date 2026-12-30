/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundOrder
import Mathlib.Tactic.Ring

/-! # A uniform trace bound for every boundary point of every curve

First take maxima on a finite affine cover of the compactification.
Then absorb the factor two from Hensel lifting and one extra step of the
unit filtration into the exponent of a single global boundary power.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry IsLocalRing

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito

variable {X Y : Scheme.{u}} [IsNoetherian X] {U : X.Opens}
    (p : Y ⟶ U.toScheme) [IsFiniteEtale p] [Surjective p]

/-- Fixed trace and order exponents valid simultaneously on every curve. -/
theorem exists_uniform_trace_exponents :
    ∃ (N m : ℕ), ∀ {C : Scheme.{u}} [IsIntegral C] (W : C.Opens)
      (g : C ⟶ X) (hg : g ⁻¹ᵁ U = W) (hW : (W : Set C).Nonempty)
      (x : C) [IsDiscreteValuationRing (C.presheaf.stalk x)],
      ∃ (V : X.Opens) (hx : g x ∈ V) (f : Γ(X, V)),
        TraceChart p f ∧ HasIntegralTrace p f N ∧
        traceGerm g x hx f ∉ maximalIdeal (C.presheaf.stalk x) ^
          (m * (curveModulus U W g hg (boundaryPower U 0)).orderAt hW x + 1) := by
  classical
  choose s N m hs _ hm using fun V : X.affineOpens => exists_affine_trace_bound p V.property
  have ho : TopologicalSpace.IsOpenCover fun V : X.affineOpens => V.val :=
    iSup_affineOpens_eq_top X
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover _
    (fun V : X.affineOpens => V.val.isOpen) ho.iSup_set_eq_univ.ge
  refine ⟨S.sup N, S.sup m, ?_⟩
  intro C _ W g hg hW x _
  obtain ⟨V, hV, hx⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ (g x)))
  obtain ⟨f, hf, hnot⟩ := exists_traceGerm_notMem U W g hg hW x V.property hx (s V)
    ((Ideal.pow_le_pow_right (Finset.le_sup (f := m) hV)).trans (hm V))
  exact ⟨V.val, hx, f, (hs V f hf).1, (hs V f hf).2.mono (Finset.le_sup hV), hnot⟩

/-- A single thickening of the ambient boundary supplies a sufficient
principal-unit depth at every boundary point of every curve. -/
def GlobalTraceBound (R : ℕ) : Prop :=
  ∀ {C : Scheme.{u}} [IsIntegral C] (W : C.Opens)
      (g : C ⟶ X) (hg : g ⁻¹ᵁ U = W) (hW : (W : Set C).Nonempty)
      (x : C) [IsDiscreteValuationRing (C.presheaf.stalk x)], x ∉ W →
      ∃ (V : X.Opens) (hx : g x ∈ V) (f : Γ(X, V)) (N n : ℕ),
        TraceChart p f ∧ HasIntegralTrace p f N ∧
        traceGerm g x hx f ∉ maximalIdeal (C.presheaf.stalk x) ^ (n + 1) ∧
        2 * (n * N) + 1 ≤ (curveModulus U W g hg (boundaryPower U R)).orderAt hW x

/-- Every finite étale cover admits a uniform trace bound on all curves. -/
theorem exists_global_trace_bound : ∃ R, GlobalTraceBound p R := by
  obtain ⟨N, m, h⟩ := exists_uniform_trace_exponents p
  refine ⟨2 * m * N, ?_⟩
  intro C _ W g hg hW x _ hx
  obtain ⟨V, hV, f, hf, ht, hn⟩ := h W g hg hW x
  let r := (curveModulus U W g hg (boundaryPower U 0)).orderAt hW x
  have hr : 1 ≤ r := le_orderAt_curveModulus_boundaryPower U W g hg hW x hx 0
  refine ⟨V, hV, f, N, m * r, hf, ht, hn, ?_⟩
  rw [orderAt_curveModulus_boundaryPower]
  calc
    2 * (m * r * N) + 1 ≤ 2 * (m * r * N) + r := Nat.add_le_add_left hr _
    _ = r * (2 * m * N + 1) := by ring

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
