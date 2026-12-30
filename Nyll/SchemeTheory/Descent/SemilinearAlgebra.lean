/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Galois.Basic

/-! # Descent of commutative algebras with a semilinear Galois action -/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Algebra

namespace AlgebraicGeometry.SemilinearDescent

variable {E L : Type*} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L]

/-- A finite separating tensor for all the automorphisms at once. -/
theorem exists_separating_tensor (E L : Type*) [Field E] [Field L] [Algebra E L]
    [FiniteDimensional E L] :
    ∃ (n : ℕ) (x y : Fin n → L), (∑ j, x j * y j) = 1 ∧
      ∀ σ : Gal(L/E), σ ≠ 1 → ∑ j, x j * σ (y j) = 0 := by
  classical
  let ev (σ : Gal(L/E)) : L ⊗[E] L →ₐ[E] L :=
    Algebra.TensorProduct.lift (AlgHom.id E L) σ.toAlgHom (fun _ _ ↦ Commute.all _ _)
  have hsep (σ : Gal(L/E)) (hσ : σ ≠ 1) :
      ∃ t, ev 1 t = 1 ∧ ev σ t = 0 := by
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.mp hσ
    change σ a ≠ a at ha
    refine ⟨(a - σ a)⁻¹ ⊗ₜ[E] a - ((a - σ a)⁻¹ * σ a) ⊗ₜ[E] 1, ?_, ?_⟩
    · simp only [ev, map_sub, Algebra.TensorProduct.lift_tmul]
      change (a - σ a)⁻¹ * a - ((a - σ a)⁻¹ * σ a) * 1 = 1
      rw [mul_one, ← mul_sub]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr ha.symm)
    · simp only [map_sub, TensorProduct.lift_tmul, map_inv₀, AlgHom.coe_id, id_eq,
        AlgEquiv.coe_toAlgHom, map_one, mul_one, sub_self, ev]
  let I := {σ : Gal(L/E) // σ ≠ 1}
  choose t ht hs using fun σ : I ↦ hsep σ.val σ.property
  obtain ⟨n, x, y, he⟩ := TensorProduct.exists_sum_tmul_eq (∏ σ, t σ)
  have h (σ : Gal(L/E)) : ∑ j, x j * σ (y j) = ∏ τ, ev σ (t τ) := by
    rw [← map_prod, he, map_sum]
    simp only [TensorProduct.lift_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom, ev]
  refine ⟨n, x, y, ?_, ?_⟩
  · simpa only [AlgEquiv.one_apply, ht, Finset.prod_const_one] using h 1
  · intro σ hσ
    rw [h]
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨σ, hσ⟩ : I))
    exact hs ⟨σ, hσ⟩

variable {B : Type*} [CommRing B] [Algebra E B]
    (ρ : Gal(L/E) →* (B ≃ₐ[E] B))

/-- The fixed algebra of a Galois action. -/
def fixed : Subalgebra E B where
  carrier := {b | ∀ σ, ρ σ b = b}
  zero_mem' := fun _ ↦ map_zero _
  one_mem' := fun _ ↦ map_one _
  add_mem' := fun {x y} hx hy σ ↦ by rw [map_add, hx σ, hy σ]
  mul_mem' := fun {x y} hx hy σ ↦ by rw [map_mul, hx σ, hy σ]
  algebraMap_mem' := fun x σ ↦ (ρ σ).commutes x

/-- Sum of all conjugates, valued in the fixed algebra. -/
def orbitSum : B →+ fixed ρ where
  toFun b := ⟨∑ σ, ρ σ b, fun τ ↦ by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ ↦ by
      change ρ τ (ρ σ b) = ρ (τ * σ) b
      rw [map_mul]; rfl)⟩
  map_zero' := Subtype.ext (by simp only [map_zero, Finset.sum_const_zero, ZeroMemClass.coe_zero])
  map_add' _ _ := Subtype.ext (by simp only [map_add, Finset.sum_add_distrib,
      AddMemClass.coe_add])

variable [Algebra L B] [IsScalarTower E L B] [IsGalois E L]
    (hρ : ∀ (σ : Gal(L/E)) (l : L), ρ σ (algebraMap L B l) = algebraMap L B (σ l))

local notation "r" => algebraMap L B
local notation "m" => AlgHom.liftEquiv E L (fixed ρ) B (Subalgebra.val (fixed ρ))

include hρ in
theorem orbitSum_mul (x : L) (b : fixed ρ) :
    orbitSum ρ (r x * b.val) = trace E L x • b := by
  apply Subtype.ext
  change ∑ σ, ρ σ (r x * b.val) = trace E L x • b.val
  have hb (σ : Gal(L/E)) : ρ σ b.val = b.val := b.property σ
  simp only [map_mul, hb, hρ]
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply E L B, trace_eq_sum_automorphisms,
    map_sum, Finset.sum_mul]

private def reconstruct {n : ℕ} (x y : Fin n → L) : B →+ L ⊗[E] fixed ρ where
  toFun b := ∑ j, x j ⊗ₜ[E] orbitSum ρ (r (y j) * b)
  map_zero' := by simp only [mul_zero, map_zero, TensorProduct.tmul_zero, Finset.sum_const_zero]
  map_add' _ _ := by simp only [mul_add, map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]

variable {n : ℕ} {x y : Fin n → L} (h₁ : ∑ j, x j * y j = 1)
    (h₀ : ∀ σ : Gal(L/E), σ ≠ 1 → ∑ j, x j * σ (y j) = 0)

include h₁ h₀ in
private theorem separating_trace (l : L) : ∑ j, trace E L (y j * l) • x j = l := by
  classical
  simp only [smul_def, trace_eq_sum_automorphisms, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single (1 : Gal(L/E))]
  · simp only [AlgEquiv.one_apply]
    conv_lhs => arg 2; ext j; rw [mul_comm, ← mul_assoc]
    rw [← Finset.sum_mul, h₁, one_mul]
  · intro σ _ hσ
    conv_lhs => arg 2; ext j; rw [mul_comm, ← mul_assoc]
    rw [← Finset.sum_mul, h₀ σ hσ, zero_mul]
  · simp only [Finset.mem_univ, not_true_eq_false, AlgEquiv.one_apply, IsEmpty.forall_iff]

include h₁ h₀ hρ in
private theorem reconstruct_left :
    Function.LeftInverse (reconstruct ρ x y) m := by
  intro t
  induction t with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul l a =>
    rw [AlgHom.liftEquiv_tmul, Algebra.smul_def]
    change ∑ j, x j ⊗ₜ[E] orbitSum ρ (r (y j) * (r l * a.val)) = l ⊗ₜ[E] a
    simp only [← mul_assoc, ← map_mul, orbitSum_mul ρ hρ, ← TensorProduct.smul_tmul]
    rw [← TensorProduct.sum_tmul, separating_trace h₁ h₀]

include h₁ h₀ hρ in
omit [IsGalois E L] in
private theorem reconstruct_right :
    Function.RightInverse (reconstruct ρ x y) m := by
  classical
  intro b
  change m (∑ j, x j ⊗ₜ[E] orbitSum ρ (r (y j) * b)) = b
  simp only [map_sum, AlgHom.liftEquiv_tmul, Algebra.smul_def]
  change ∑ j, r (x j) * (∑ σ, ρ σ (r (y j) * b)) = b
  simp only [map_mul, hρ, Finset.mul_sum, ← mul_assoc]
  simp only [← map_mul (algebraMap L B)]
  rw [Finset.sum_comm, Finset.sum_eq_single (1 : Gal(L/E))]
  · simp only [AlgEquiv.one_apply, map_one]
    rw [← Finset.sum_mul, ← map_sum, h₁, map_one, one_mul]
  · intro σ _ hσ
    rw [← Finset.sum_mul, ← map_sum, h₀ σ hσ, map_zero, zero_mul]
  · simp only [Finset.mem_univ, not_true_eq_false, AlgEquiv.one_apply, map_mul, map_one,
      IsEmpty.forall_iff]

include hρ in
/-- Galois descent, without a finiteness assumption on the algebra. -/
theorem bijective_lift : Function.Bijective m := by
  obtain ⟨n, x, y, h₁, h₀⟩ := exists_separating_tensor E L
  exact ⟨(reconstruct_left ρ hρ h₁ h₀).injective, (reconstruct_right ρ hρ h₁ h₀).surjective⟩

end AlgebraicGeometry.SemilinearDescent
