/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Unramified.Finite

/-! # A common denominator for separability elements

The diagonal element of an unramified cover lives in the tensor product over
the base curve. Multiplication by a fixed cleared diagonal of the base balances
the two actions and gives a tensor over the polynomial ring.
-/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open scoped _root_.TensorProduct

variable {R A S : Type*} [CommRing R] [CommRing A] [CommRing S]
  [Algebra R A] [Algebra R S] [Algebra A S] [IsScalarTower R A S]

/-- The diagonal of a finite map split after clearing a specified denominator. -/
def HasDiagonal (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (d : R) : Prop :=
  ∃ e : S ⊗[R] S, TensorProduct.lmul' R e = algebraMap R S d ∧
    ∀ s : S, (1 ⊗ₜ[R] s) * e = (s ⊗ₜ[R] 1) * e

private lemma balanced (e : S ⊗[R] S)
    (h : ∀ a : A, (1 ⊗ₜ[R] algebraMap A S a) * e = (algebraMap A S a ⊗ₜ[R] 1) * e) :
    ∃ f : S ⊗[A] S →ₗ[A] S ⊗[R] S, ∀ x y, f (x ⊗ₜ[A] y) = (x ⊗ₜ[R] y) * e := by
  let g : S →ₗ[A] S →ₗ[A] S ⊗[R] S := LinearMap.mk₂ A (fun x y ↦ (x ⊗ₜ[R] y) * e)
    (fun x x' y ↦ by rw [TensorProduct.add_tmul, add_mul])
    (fun a x y ↦ by rw [← TensorProduct.smul_tmul', smul_mul_assoc])
    (fun x y y' ↦ by rw [TensorProduct.tmul_add, add_mul])
    (fun a x y ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, TensorProduct.algebraMap_apply,
        mul_left_comm, ← h, ← mul_assoc, TensorProduct.tmul_mul_tmul, mul_one, mul_comm y])
  exact ⟨_root_.TensorProduct.lift g, fun _ _ ↦ rfl⟩

private lemma balanced_mul (e : S ⊗[R] S) (f : S ⊗[A] S →ₗ[A] S ⊗[R] S)
    (hf : ∀ x y, f (x ⊗ₜ[A] y) = (x ⊗ₜ[R] y) * e) (x y : S) (z : S ⊗[A] S) :
    f ((x ⊗ₜ[A] y) * z) = (x ⊗ₜ[R] y) * f z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => rw [TensorProduct.tmul_mul_tmul, hf, hf, ← mul_assoc, TensorProduct.tmul_mul_tmul]
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]

private lemma balanced_diag (e : S ⊗[R] S) (f : S ⊗[A] S →ₗ[A] S ⊗[R] S)
    (hf : ∀ x y, f (x ⊗ₜ[A] y) = (x ⊗ₜ[R] y) * e) (z : S ⊗[A] S) :
    TensorProduct.lmul' R (f z) = TensorProduct.lmul' A z * TensorProduct.lmul' R e := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => rw [hf, map_mul, TensorProduct.lmul'_apply_tmul, TensorProduct.lmul'_apply_tmul]
  | add _ _ ha hb => rw [map_add, map_add, ha, hb, map_add, add_mul]

/-- A finite unramified cover introduces no further denominator. -/
theorem HasDiagonal.trans (S : Type*) [CommRing S] [Algebra R S] [Algebra A S]
    [IsScalarTower R A S] [FormallyUnramified A S] [EssFiniteType A S]
    {d : R} (h : HasDiagonal R A d) : HasDiagonal R S d := by
  obtain ⟨e, he, he'⟩ := h
  let ι := IsScalarTower.toAlgHom R A S
  let g := TensorProduct.map ι ι
  have hg (a : A) : (1 ⊗ₜ[R] algebraMap A S a) * g e = (algebraMap A S a ⊗ₜ[R] 1) * g e := by
    simpa [g, ι] using congrArg g (he' a)
  have hg' : TensorProduct.lmul' R (g e) = algebraMap R S d := by
    rw [IsScalarTower.algebraMap_apply R A S, ← he]
    clear he he' hg
    induction e using TensorProduct.inductionOn with
    | tmul a b => simp only [TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom',
        TensorProduct.lmul'_apply_tmul, map_mul, g, ι]
    | add _ _ ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  obtain ⟨f, hf⟩ := balanced (g e) hg
  refine ⟨f (FormallyUnramified.elem A S), ?_, fun s ↦ ?_⟩
  · rw [balanced_diag _ _ hf, FormallyUnramified.lmul_elem, one_mul, hg']
  · rw [← balanced_mul _ _ hf, ← balanced_mul _ _ hf, FormallyUnramified.one_tmul_mul_elem]

end Algebra.CurveCovers
