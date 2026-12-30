/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.OverlapFamily
public import Nyll.SchemeTheory.RingTheory.CurveCovers.SplitBasis

/-! # Differentiating the transition rule of a split basis -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k I ι : Type*} [Field k] {S : I → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra k (S i)] [∀ i, Algebra k[X] (S i)] [∀ i, IsScalarTower k k[X] (S i)]
variable {T : I → Type*} [∀ i, CommRing (T i)] [∀ i, Algebra k (T i)]
  [∀ i, Algebra k[X] (T i)] [∀ i, IsScalarTower k k[X] (T i)]
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, Algebra k (F i)]
  {P : ∀ i, AffinePair k (S i) (T i) (F i)}
  {b : ∀ i, (P i).SplitBasis ι}

/-- The diagonal transition for a monomial section, written in terms of
the reciprocal coordinate. -/
lemma monomial_transition {k S T F ι : Type*} [Field k] [CommRing S] [CommRing T] [Field F]
    [Algebra k S] [Algebra k T] [Algebra k F] [Algebra k[X] S] [Algebra k[X] T]
    {P : AffinePair k S T F} (B : P.SplitBasis ι)
    (n : ℕ) (j : ι) : P.r (B.e j) = P.u ^ (n + B.w j) *
      P.l ((X ^ n : k[X]) • B.b j) := by
  rw [Algebra.smul_def, map_mul, map_pow, map_pow, B.rel]
  change _ = P.u ^ (n + B.w j) * (P.t ^ n * (P.t ^ B.w j * _))
  rw [← mul_assoc (P.t ^ n), ← pow_add, ← mul_assoc, mul_comm (P.u ^ _), P.cancel, one_mul]

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra k[X] A]
  [∀ i, Algebra A (S i)] [∀ i, IsScalarTower k A (S i)] [∀ i, IsScalarTower k[X] A (S i)]
variable {B : Type*} [CommRing B] [Algebra k B] [Algebra k[X] B]
  [∀ i, Algebra B (T i)] [∀ i, IsScalarTower k B (T i)] [∀ i, IsScalarTower k[X] B (T i)]

/-- The two fixed base charts are compatible in every fibre. -/
def ClearsBase (P : ∀ i, AffinePair k (S i) (T i) (F i)) (A B : Type*)
    [CommRing A] [CommRing B] [∀ i, Algebra A (S i)] [∀ i, Algebra B (T i)] : Prop :=
  ∀ a : A, ∃ (n : ℕ) (z : B), ∀ i, (P i).r (algebraMap B (T i) z) =
    (P i).u ^ n * (P i).l (algebraMap A (S i) a)

variable {R : Subalgebra k (I → k)}
  {C : Subalgebra k (∀ i, S i)} {E : Subalgebra k (∀ i, T i)}
  {H : IsFrame (polyBasis (fun a ↦ (b a).b)) R C}
  {G : IsFrame (polyBasis (fun a ↦ (b a).e)) R E}
  {h : HasBase A C} {h' : HasBase B E} {d : R →ₗ[k] k} {i : I}

omit [Algebra k[X] A] [∀ i, IsScalarTower k[X] A (S i)] in
/-- The relative derivatives on the two charts transform with the same
power of the parameter as the original basis elements. -/
theorem RelativeTangent.transition [FormallyUnramified A (S i)]
    (D : RelativeTangent H h i d) (D' : RelativeTangent G h' i d)
    (hc : ClearsBase P A B) {w : ι → ℕ} (hw : ∀ a, (b a).w = w) (n : ℕ) (j : ι) :
    (P i).u ^ (n + w j) * (P i).l (D.D (H.vec (n, j))) =
      (P i).r (D'.D (G.vec (0, j))) := by
  let l : C →ₐ[k] (∀ i, F i) := AlgHom.pi fun a ↦ (P a).l.comp (special C a)
  let r : E →ₐ[k] (∀ i, F i) := AlgHom.pi fun a ↦ (P a).r.comp (special E a)
  let u := h'.inc (algebraMap k[X] B X)
  have hu (a : I) : r u a = (P a).u := by
    change (P a).r (algebraMap B (T a) (algebraMap k[X] B X)) = _
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  have hr : Function.Injective r := by
    intro x y he
    exact Subtype.ext (funext fun a ↦ (P a).ir (congrFun he a))
  have hp (s : R) : r (G.params s) = l (H.params s) := by
    funext a
    change (P a).r (algebraMap k (T a) (s.val a)) = (P a).l (algebraMap k (S a) (s.val a))
    rw [AlgHom.commutes, AlgHom.commutes]
  have hv (m : ℕ) (j : ι) :
      r (G.vec (0, j)) = r u ^ (m + w j) * l (H.vec (m, j)) := by
    funext a
    rw [Pi.mul_apply, Pi.pow_apply, hu]
    change (P a).r (polyBasis (fun l ↦ (b l).e) a (0, j)) = _ *
      (P a).l (polyBasis (fun l ↦ (b l).b) a (m, j))
    rw [polyBasis_apply, polyBasis_apply, pow_zero, one_smul, ← hw a]
    exact monomial_transition _ _ _
  have ha (a : A) : ∃ (m : ℕ) (z : B), r (h'.inc z) = r u ^ m * l (h.inc a) := by
    obtain ⟨m, z, hz⟩ := hc a
    refine ⟨m, z, ?_⟩
    funext j
    rw [Pi.mul_apply, Pi.pow_apply, hu]
    exact hz j
  let ev := Pi.evalAlgHom k F i
  have hn : ev (r u) ≠ 0 := by
    change r u i ≠ 0
    rw [hu]
    exact (P i).u_ne
  rw [← hu i]
  exact D.overlap l r D' ev (P i).l (P i).r (fun _ ↦ rfl) (fun _ ↦ rfl)
    hr u hn (D'.base _) hp (fun ⟨m, z⟩ ↦ ⟨_, _, hv m z⟩) ha _ _ _ (hv n j)

end Algebra.CurveCovers
