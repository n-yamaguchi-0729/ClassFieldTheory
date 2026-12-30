/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.OverlapDerivation
public import Nyll.SchemeTheory.RingTheory.CurveCovers.FamilyTangents

/-! # Comparing two relative tangents on the overlap of two families -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

variable {k I κ : Type*} [Field k] {S : I → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra k (S i)]
variable {e : ∀ i, Module.Basis κ k (S i)} {R : Subalgebra k (I → k)}
  {C : Subalgebra k (∀ i, S i)} {H : IsFrame e R C}
variable {A : Type*} [CommRing A] [Algebra k A] [∀ i, Algebra A (S i)]
  [∀ i, IsScalarTower k A (S i)]

variable {T : I → Type*} [∀ i, CommRing (T i)] [∀ i, Algebra k (T i)]
  {B : Type*} [CommRing B] [Algebra k B] [∀ i, Algebra B (T i)]
  [∀ i, IsScalarTower k B (T i)]
  {g : ∀ i, Module.Basis κ k (T i)} {E : Subalgebra k (∀ i, T i)}
  {G : IsFrame g R E} {h : HasBase A C} {h' : HasBase B E}
variable {U : Type*} [CommRing U] [Algebra k U] (l : C →ₐ[k] U) (r : E →ₐ[k] U)

private lemma clear_vectors (H : IsFrame e R C) (u : E)
    (hp : ∀ s, ∃ z, r z = l (H.params s))
    (hv : ∀ j, ∃ (n : ℕ) (y : E), r y = r u ^ n * l (H.vec j)) :
    ∀ x, ∃ (n : ℕ) (y : E), r y = r u ^ n * l x := by
  intro x
  induction x using H.induction with
  | hz => exact ⟨0, 0, by simp only [map_zero, pow_zero, mul_zero]⟩
  | hm s j =>
    obtain ⟨z, hz⟩ := hp s
    obtain ⟨n, y, hy⟩ := hv j
    exact ⟨n, z * y, by rw [map_mul, hz, hy, mul_left_comm, map_mul]⟩
  | ha _ _ h₁ h₂ =>
    obtain ⟨n, y, hy⟩ := h₁
    obtain ⟨m, z, hz⟩ := h₂
    refine ⟨n + m, u ^ m * y + u ^ n * z, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hy, hz, map_add, pow_add]
    ring
  | hs a x hx =>
    obtain ⟨n, y, hy⟩ := hx
    exact ⟨n, a • y, by rw [map_smul, hy, map_smul, mul_smul_comm]⟩

/-- On the common open, the derivatives satisfy the same transition rule
as the sections, because the transition parameter is constant. -/
theorem RelativeTangent.overlap {i : I} [FormallyUnramified A (S i)] {d : R →ₗ[k] k}
    (D : RelativeTangent H h i d) (D' : RelativeTangent G h' i d)
    {F : Type*} [Field F] [Algebra k F] (ev : U →ₐ[k] F)
    (φ : S i →ₐ[k] F) (ψ : T i →ₐ[k] F)
    (hl : ∀ x, ev (l x) = φ (special C i x)) (hr : ∀ x, ev (r x) = ψ (special E i x))
    (hr' : Function.Injective r) (u : E) (hne : ev (r u) ≠ 0) (hu : D'.D u = 0)
    (hp : ∀ s, r (G.params s) = l (H.params s))
    (hv : ∀ j, ∃ (n : ℕ) (y : E), r y = r u ^ n * l (H.vec j))
    (ha : ∀ a : A, ∃ (n : ℕ) (b : B), r (h'.inc b) = r u ^ n * l (h.inc a)) :
    ∀ (x : C) (n : ℕ) (y : E), r y = r u ^ n * l x →
      ev (r u) ^ n * φ (D.D x) = ψ (D'.D y) := by
  have hD' := D'.leibniz.map ψ
  rw [show ψ.comp (special E i) = ev.comp r from AlgHom.ext fun x ↦ (hr x).symm] at hD'
  obtain ⟨L, hL, hm⟩ := overlap_derivation l r ev hr' u hne
    (clear_vectors l r H u (fun s ↦ ⟨_, hp s⟩) hv) hD'
    (by rw [LinearMap.comp_apply, hu, map_zero])
  rw [show ev.comp l = φ.comp (special C i) from AlgHom.ext hl] at hL
  have hD := D.leibniz.map φ
  have he : L = φ.toLinearMap.comp D.D := by
    apply H.tangent_ext h i φ hL hD
    · intro a
      obtain ⟨n, b, hb⟩ := ha a
      have he := hm _ _ _ hb
      rw [LinearMap.comp_apply, D'.base, map_zero] at he
      rw [LinearMap.comp_apply, D.base, map_zero]
      exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hne)
    · intro s
      have he := hm (H.params s) 0 (G.params s) (by rw [pow_zero, one_mul, hp])
      rw [pow_zero, one_mul, LinearMap.comp_apply, D'.param, AlgHom.toLinearMap_apply,
        AlgHom.commutes] at he
      rw [he, LinearMap.comp_apply, D.param, AlgHom.toLinearMap_apply, AlgHom.commutes]
  rw [he] at hm
  exact hm

end Algebra.CurveCovers
