/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenJoin

/-! # A periodic determinant with identified image modules -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Module.FiniteLength
open scoped TensorProduct

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Det

variable {R : Type u} [CommRing R] [IsLocalRing R]

local notation "k" => ResidueField R
local notation "δ" => Module.FiniteLength.determinant R
local notation "ℓ" => moduleLength R

namespace Seq

variable {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]

/-- Short exact sequence given by one half of an exact two-periodic complex. -/
def periodic (φ ψ : B →ₗ[R] B) (he : Function.Exact ψ φ) (h : IsFiniteLength R B) :
    Seq R (LinearMap.range ψ) B (LinearMap.range φ) where
  i := (LinearMap.range ψ).subtype
  p := φ.rangeRestrict
  inj := (LinearMap.range ψ).subtype_injective
  surj := LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict φ)
  ex := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
    exact he.linearMap_ker_eq
  left := h.of_injective (LinearMap.range ψ).subtype_injective
  mid := h
  right := h.of_injective (LinearMap.range φ).subtype_injective

theorem periodic_join (φ ψ : B →ₗ[R] B) (he : Function.Exact ψ φ) (h : IsFiniteLength R B)
    (a : δ (LinearMap.range ψ)) (c : δ (LinearMap.range φ)) :
    (periodic φ ψ he h).join a c = periodicGamma φ ψ he h (a ⊗ₜ[k] c) := rfl

theorem periodic_compare (φ ψ : B →ₗ[R] B) (he : Function.Exact ψ φ)
    (hf : Function.Exact φ ψ) (h : IsFiniteLength R B)
    (a : δ (LinearMap.range φ)) (c : δ (LinearMap.range ψ)) :
    (periodic ψ φ hf h).join a c =
      ((-1 : k) ^ (ℓ (LinearMap.range φ) * ℓ (LinearMap.range ψ)) *
        ↑(periodicDeterminant φ ψ hf he h)) • (periodic φ ψ he h).join c a := by
  have e := periodicDeterminant_spec φ ψ hf he h
  unfold IsPeriodicDeterminant at e
  have v := DFunLike.congr_fun e (c ⊗ₜ[k] a)
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
    LinearMap.smul_apply] at v
  exact v

variable (s : Seq R A B C) (t : Seq R C B A) {φ ψ : B →ₗ[R] B}

/-- Identify the source of the inclusion with the image of the corresponding differential. -/
def imageEquiv (e : s.i.comp t.p = φ) : A ≃ₗ[R] LinearMap.range φ :=
  (LinearEquiv.ofInjective s.i s.inj).trans (LinearEquiv.ofEq _ _ (by
    rw [← e, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr t.surj)]))

theorem imageEquiv_join (e : s.i.comp t.p = φ) (f : t.i.comp s.p = ψ)
    (he : Function.Exact φ ψ) (a : δ A) (c : δ C) :
    (periodic ψ φ he s.mid).join
      (detMap s.left (periodic ψ φ he s.mid).left (s.imageEquiv t e) a)
      (detMap s.right (periodic ψ φ he s.mid).right (t.imageEquiv s f) c) =
      s.join a c := by
  have h := s.natural (periodic ψ φ he s.mid) (s.imageEquiv t e) (LinearEquiv.refl R B)
    (t.imageEquiv s f) rfl (by
      refine LinearMap.ext fun b => Subtype.ext ?_
      exact DFunLike.congr_fun f.symm b) a c
  exact h.trans (detMap_refl _ _)

/-- The determinant compares the two presentations even after changing image modules. -/
theorem compare (e : s.i.comp t.p = φ) (f : t.i.comp s.p = ψ)
    (he : Function.Exact φ ψ) (hf : Function.Exact ψ φ) (a : δ A) (c : δ C) :
    s.join a c = ((-1 : k) ^ (ℓ A * ℓ C) *
      ↑(periodicDeterminant φ ψ he hf s.mid)) • t.join c a := by
  have v := periodic_compare φ ψ hf he s.mid
    (detMap s.left (periodic ψ φ he s.mid).left (s.imageEquiv t e) a)
    (detMap s.right (periodic ψ φ he s.mid).right (t.imageEquiv s f) c)
  rw [s.imageEquiv_join t e f he a c, t.imageEquiv_join s f e hf c a,
    ← length_eq s.left (periodic ψ φ he s.mid).left (s.imageEquiv t e),
    ← length_eq s.right (periodic ψ φ he s.mid).right (t.imageEquiv s f)] at v
  exact v

end Seq

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Det
