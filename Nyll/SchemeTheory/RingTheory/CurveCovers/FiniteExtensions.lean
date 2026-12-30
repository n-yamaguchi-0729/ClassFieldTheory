/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.OrderEquivalence
public import Nyll.SchemeTheory.RingTheory.CurveCovers.FiniteCharts

/-! # Finiteness of extensions unramified on both charts -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial
open scoped IntermediateField

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

variable [IsAlgClosed k] {O Q : LineOrder k K}
  {I : Type*} {L : I → Type u} [∀ i, Field (L i)] [∀ i, Algebra k (L i)]
  [∀ i, Algebra K (L i)]

private lemma finite_extended_orders_of_degree
    (hp : parameter k O.A K * parameter k Q.A K = 1)
    (hr : Module.finrank k[X] O.A = Module.finrank k[X] Q.A)
    (D : ∀ i, ExtendedOrder O (L i)) (E : ∀ i, ExtendedOrder Q (L i))
    (N : ℕ) (hn : ∀ i, Module.finrank K (L i) = N)
    (hd : ∀ i j, Nonempty (L i ≃ₐ[K] L j) → i = j) : Finite I := by
  have hu (i : I) : parameter k (D i).C.A (L i) * parameter k (E i).C.A (L i) = 1 := by
    rw [(D i).parameter_eq, (E i).parameter_eq, ← map_mul, hp, map_one]
  let P := fun i ↦ normalPair (hu i)
  let p := normalPair hp
  have move (n : ℕ) (x : O.A) (y : Q.A) (h : p.l x = p.t ^ n * p.r y) (i : I) :
      (P i).l (algebraMap O.A (D i).C.A x) =
        (P i).t ^ n * (P i).r (algebraMap Q.A (E i).C.A y) := by
    change algebraMap O.A K x = parameter k O.A K ^ n * algebraMap Q.A K y at h
    change algebraMap (D i).C.A (L i) _ =
      parameter k (D i).C.A (L i) ^ n * algebraMap (E i).C.A (L i) _
    rw [(D i).commutes, (E i).commutes, (D i).parameter_eq, h, map_mul, map_pow]
  have hc : CompatibleBase P O.A Q.A := by
    constructor
    · intro x
      obtain ⟨n, y, hy⟩ := p.clear_l x
      exact ⟨n, y, move n x y hy⟩
    · intro y
      obtain ⟨n, x, hx⟩ := p.clear_r y
      exact ⟨n, x, move n x y hx⟩
  obtain ⟨d, hd', h₀⟩ := O.denominator
  obtain ⟨f, hf, h₁⟩ := Q.denominator
  refine finite_charts hc (N := Module.finrank k[X] O.A * N) ?_ ?_ hd' hf h₀ h₁ ?_
  · intro i
    rw [(D i).rank_eq, hn]
  · intro i
    rw [(E i).rank_eq, hn, hr]
  · rintro i j ⟨e⟩
    exact hd i j ⟨(D i).genericEquiv (D j) e⟩

/-- Among bounded degree extensions unramified over the two charts of a
normal proper curve, there are only finitely many isomorphism classes. -/
theorem finite_extended_orders
    (hp : parameter k O.A K * parameter k Q.A K = 1)
    (hr : Module.finrank k[X] O.A = Module.finrank k[X] Q.A)
    (D : ∀ i, ExtendedOrder O (L i)) (E : ∀ i, ExtendedOrder Q (L i))
    (N : ℕ) (hn : ∀ i, Module.finrank K (L i) ≤ N)
    (hd : ∀ i j, Nonempty (L i ≃ₐ[K] L j) → i = j) : Finite I := by
  let tag (i : I) : Fin (N + 1) := ⟨_, Nat.lt_succ_of_le (hn i)⟩
  apply finite_of_common_label tag
  intro Z f hf he
  cases isEmpty_or_nonempty Z with
  | inl h => infer_instance
  | inr h =>
    obtain ⟨z⟩ := h
    exact finite_extended_orders_of_degree (L := fun j ↦ L (f j)) hp hr
      (fun j ↦ D (f j)) (fun j ↦ E (f j)) (tag (f z)).val
      (fun i ↦ congrArg Fin.val (he i z)) (fun i j h ↦ hf (hd _ _ h))

end Algebra.CurveCovers
