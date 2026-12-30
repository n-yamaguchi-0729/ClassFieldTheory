/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Descent.SemilinearAlgebra
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.IsTensorProduct

/-! # The Frobenius twist attached to a periodic automorphism -/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Algebra FiniteField

namespace AlgebraicGeometry.SemilinearDescent

variable (E L : Type*) [Field E] [Fintype E] [Field L] [Finite L] [Algebra E L]

local notation "F" => frobeniusAlgEquivOfAlgebraic E L

/-- Send Frobenius to any element killed by the extension degree. -/
theorem exists_frobenius_action {G : Type*} [Group G] (s : G)
    (hs : s ^ Module.finrank E L = 1) : ∃ d : Gal(L/E) →* G, d F = s := by
  choose n hn using (bijective_frobeniusAlgEquivOfAlgebraic_pow E L).surjective
  change ∀ g, F ^ (n g).val = g at hn
  have he {a b : ℕ} (h : F ^ a = F ^ b) : s ^ a = s ^ b := by
    rw [pow_eq_pow_iff_modEq, orderOf_frobeniusAlgEquivOfAlgebraic] at h
    exact pow_eq_pow_iff_modEq.mpr (h.of_dvd (orderOf_dvd_iff_pow_eq_one.mpr hs))
  let d : Gal(L/E) →* G :=
    { toFun := fun g ↦ s ^ (n g).val
      map_one' := (he ((hn 1).trans (pow_zero F).symm)).trans (pow_zero s)
      map_mul' := fun g h ↦ by
        rw [← pow_add]
        apply he
        rw [pow_add, hn, hn, hn] }
  exact ⟨d, (he ((hn F).trans (pow_one F).symm)).trans (pow_one s)⟩

variable {E L} {A : Type*} [CommRing A] [Algebra E A]
    (d : Gal(L/E) →* (A ≃ₐ[E] A))

/-- Simultaneous action on the coefficients and on the original algebra. -/
def diagonal : Gal(L/E) →* ((L ⊗[E] A) ≃ₐ[E] (L ⊗[E] A)) where
  toFun σ := Algebra.TensorProduct.congr σ (d σ)
  map_one' := by
    rw [map_one]
    exact Algebra.TensorProduct.congr_refl
  map_mul' σ τ := by
    rw [map_mul]
    exact Algebra.TensorProduct.congr_trans τ σ (d τ) (d σ)

omit [Fintype E] [Finite L] in
theorem diagonal_tmul (σ : Gal(L/E)) (l : L) (a : A) :
    diagonal d σ (l ⊗ₜ[E] a) = σ l ⊗ₜ[E] d σ a := rfl

omit [Fintype E] [Finite L] in
theorem diagonal_scalars (σ : Gal(L/E)) (l : L) :
    diagonal d σ (algebraMap L (L ⊗[E] A) l) = algebraMap L (L ⊗[E] A) (σ l) := by
  change diagonal d σ (l ⊗ₜ[E] (1 : A)) = σ l ⊗ₜ[E] 1
  rw [diagonal_tmul, map_one]

omit [Fintype E] in
/-- The coefficient extension of the twist recovers the original algebra. -/
theorem bijective_twist :
    Function.Bijective (AlgHom.liftEquiv E L _ _ (fixed (diagonal d)).val) :=
  bijective_lift (diagonal d) (diagonal_scalars d)

/-- Invariance can be tested on Frobenius alone. -/
theorem mem_twist_iff (b : L ⊗[E] A) :
    b ∈ fixed (diagonal d) ↔ diagonal d F b = b := by
  refine ⟨fun h ↦ h _, fun hb σ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow E L).surjective σ
  rw [map_pow]
  suffices ∀ m : ℕ, (diagonal d F ^ m) b = b from this n.val
  intro m
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih => rw [pow_succ, AlgEquiv.mul_apply, hb, ih]

local notation "B" => fixed (diagonal d)
local notation "C" => L ⊗[E] A

omit [Fintype E] in
theorem twist_isPushout : IsPushout E L B C := by
  let m := AlgHom.liftEquiv E L _ _ (Subalgebra.val B)
  let e := AlgEquiv.ofBijective m (bijective_twist d)
  refine ⟨IsBaseChange.of_equiv e.toLinearEquiv ?_⟩
  intro x
  change m (1 ⊗ₜ[E] x) = x.val
  unfold m
  rw [AlgHom.liftEquiv_tmul, one_smul]
  rfl

/-- Maps into invariants descend to the twist, even if their source has
no prescribed structure over the constant field. -/
def twistMap {R : Type*} [CommRing R] (j : R →+* A) (h : ∀ a, d F (j a) = j a) :
    R →+* B :=
  ((Algebra.TensorProduct.includeRight : A →ₐ[E] C).toRingHom.comp j).codRestrict
    (Subalgebra.toSubring B) (by
      intro a
      apply (mem_twist_iff d _).mpr
      change diagonal d F ((1 : L) ⊗ₜ[E] j a) = (1 : L) ⊗ₜ[E] j a
      rw [diagonal_tmul, map_one, h])

omit [Fintype E] [Finite L] in
private theorem tensor_eval_equivariant (x : A →ₐ[E] E)
    (h : ∀ (σ : Gal(L/E)) (a : A), x (d σ a) = x a)
    (σ : Gal(L/E)) (t : C) :
    let ε := AlgHom.liftEquiv E L A L ((Algebra.ofId E L).comp x)
    ε (diagonal d σ t) = σ (ε t) := by
  intro ε
  induction t with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul l a =>
    unfold ε
    rw [diagonal_tmul, AlgHom.liftEquiv_tmul, AlgHom.liftEquiv_tmul]
    change σ l * algebraMap E L (x (d σ a)) = σ (l * algebraMap E L (x a))
    rw [h, map_mul, σ.commutes]

omit [Fintype E] in
/-- A rational point fixed by the twisting automorphism stays rational. -/
theorem exists_twist_point (x : A →ₐ[E] E)
    (h : ∀ (σ : Gal(L/E)) (a : A), x (d σ a) = x a) :
    ∃ y : B →ₐ[E] E, ∀ b : B, algebraMap E L (y b) =
      AlgHom.liftEquiv E L A L ((Algebra.ofId E L).comp x) b.val := by
  let ε := AlgHom.liftEquiv E L A L ((Algebra.ofId E L).comp x)
  have hx (b : B) : ∃ c : E, algebraMap E L c = ε b.val := by
    apply IntermediateField.mem_bot.mp
    apply (IsGalois.mem_bot_iff_fixed _).mpr
    intro σ
    have he : ε (diagonal d σ b.val) = σ (ε b.val) := tensor_eval_equivariant d x h σ b.val
    exact he.symm.trans (congrArg ε (b.property σ))
  choose v hv using hx
  let y : B →ₐ[E] E :=
    { toFun := v
      map_zero' := (algebraMap E L).injective (by
          rw [hv]
          simp only [ZeroMemClass.coe_zero, map_zero])
      map_one' := (algebraMap E L).injective (by
          rw [hv]
          simp only [OneMemClass.coe_one, map_one])
      map_add' := fun a b ↦ (algebraMap E L).injective (by
          rw [hv, map_add, hv, hv]
          simp only [AddMemClass.coe_add, map_add])
      map_mul' := fun a b ↦ (algebraMap E L).injective (by
          rw [hv, map_mul, hv, hv]
          simp only [MulMemClass.coe_mul, map_mul])
      commutes' := fun c ↦ (algebraMap E L).injective (by
        rw [hv]
        exact (ε.restrictScalars E).commutes c) }
  exact ⟨y, hv⟩

/-- Descent of a fixed rational point, checked on the generator. -/
theorem exists_twist_point_frob (x : A →ₐ[E] E) (h : ∀ a, x (d F a) = x a) :
    ∃ y : B →ₐ[E] E, ∀ b : B, algebraMap E L (y b) =
      AlgHom.liftEquiv E L A L ((Algebra.ofId E L).comp x) b.val := by
  apply exists_twist_point d x
  intro σ a
  obtain ⟨n, rfl⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow E L).surjective σ
  rw [map_pow]
  suffices ∀ m : ℕ, x ((d F ^ m) a) = x a from this n.val
  intro m
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, h, ih]

end AlgebraicGeometry.SemilinearDescent
