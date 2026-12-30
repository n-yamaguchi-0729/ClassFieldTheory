/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenDeterminant

/-! # Functoriality and a change of sign for determinant vectors -/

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

open CategoryTheory

variable {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]

/-- Regard a finite-length module as an object of the determinant functor. -/
abbrev obj (h : IsFiniteLength R A) : FiniteLengthModuleIso R :=
  ⟨⟨ModuleCat.of R A, h⟩⟩

/-- Regard an isomorphism as a morphism of finite-length modules. -/
abbrev arrow (hA : IsFiniteLength R A) (hB : IsFiniteLength R B)
    (e : A ≃ₗ[R] B) : obj hA ⟶ obj hB :=
  ⟨ObjectProperty.isoMk _ e.toModuleIso⟩

/-- Transport of determinant vectors along an isomorphism. -/
def detMap (hA : IsFiniteLength R A) (hB : IsFiniteLength R B)
    (e : A ≃ₗ[R] B) : δ A ≃ₗ[k] δ B :=
  (determinantFunctor R).mapLinearEquiv (arrow hA hB e)

theorem length_eq (hA : IsFiniteLength R A) (hB : IsFiniteLength R B)
    (e : A ≃ₗ[R] B) : ℓ A = ℓ B :=
  (determinantFunctor R).map_length (arrow hA hB e)

theorem detMap_refl (h : IsFiniteLength R A) (a : δ A) :
    detMap h h (LinearEquiv.refl R A) a = a := by
  have e := determinantFunctor_map_unit_smul (obj h) 1
    (arrow h h (LinearEquiv.refl R A)) (fun m => (one_smul R m).symm) a
  simp only [Units.val_one, map_one, one_pow] at e
  exact e.trans (one_smul k a)

theorem detMap_neg (h : IsFiniteLength R A) (a : δ A) :
    detMap h h (LinearEquiv.smulOfUnit (-1 : Rˣ)) a =
      (-1 : k) ^ ℓ A • a := by
  have e := determinantFunctor_map_unit_smul (obj h) (-1)
    (arrow h h (LinearEquiv.smulOfUnit (-1 : Rˣ))) (fun _ => rfl) a
  simp only [Units.val_neg, Units.val_one, map_neg, map_one] at e
  exact e

namespace Seq

variable (s : Seq R A B C)

theorem natural {A' B' C' : Type u} [AddCommGroup A'] [Module R A']
    [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
    (t : Seq R A' B' C') (e : A ≃ₗ[R] A') (f : B ≃ₗ[R] B') (g : C ≃ₗ[R] C')
    (hi : t.i.comp e.toLinearMap = f.toLinearMap.comp s.i)
    (hp : t.p.comp f.toLinearMap = g.toLinearMap.comp s.p)
    (a : δ A) (c : δ C) :
    t.join (detMap s.left t.left e a) (detMap s.right t.right g c) =
      detMap s.mid t.mid f (s.join a c) := by
  have h := determinantExactSequenceMap_natural
    (K := obj s.left) (L := obj s.mid) (M := obj s.right)
    (K' := obj t.left) (L' := obj t.mid) (M' := obj t.right)
    s.i s.p t.i t.p s.inj s.surj s.ex t.inj t.surj t.ex
    (arrow s.left t.left e) (arrow s.mid t.mid f) (arrow s.right t.right g) hi hp
  have h' := DFunLike.congr_fun h (a ⊗ₜ[k] c)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at h'
  exact h'

/-- Reverse the orientation of the left map in a short exact sequence. -/
def flip : Seq R A B C where
  i := -s.i
  p := s.p
  inj := by
    intro a b h
    apply s.inj
    exact neg_injective h
  surj := s.surj
  ex := by
    intro b
    rw [s.ex b]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨-a, by rw [LinearMap.neg_apply, map_neg, neg_neg]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨-a, map_neg _ _⟩
  left := s.left
  mid := s.mid
  right := s.right

theorem join_flip (a : δ A) (c : δ C) :
    s.flip.join a c = (-1 : k) ^ ℓ A • s.join a c := by
  have h := s.flip.natural s (LinearEquiv.smulOfUnit (-1 : Rˣ))
    (LinearEquiv.refl R B) (LinearEquiv.refl R C) (by
      refine LinearMap.ext fun x => ?_
      change s.i ((↑(-1 : Rˣ) : R) • x) = -s.i x
      rw [Units.val_neg, Units.val_one, neg_one_smul, map_neg]) rfl a c
  change s.join (detMap s.left s.left _ a) (detMap s.right s.right _ c) =
    detMap s.mid s.mid _ (s.flip.join a c) at h
  rw [detMap_neg, detMap_refl, detMap_refl, join_smul] at h
  exact h.symm

end Seq

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Det
