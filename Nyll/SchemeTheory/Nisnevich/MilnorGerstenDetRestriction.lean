/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenPeriodic
public import StacksFrontier.AlgebraicGeometry.Chow.DeterminantsFiniteLength.RestrictScalars

/-! # Restriction of scalars for the periodic determinant -/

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

variable {S : Type u} [CommRing S] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)]
    (hκ : Function.Bijective (ResidueField.map (algebraMap R S)))

namespace Seq

variable {A B C : Type u} [AddCommGroup A] [Module R A] [Module S A] [IsScalarTower R S A]
    [AddCommGroup B] [Module R B] [Module S B] [IsScalarTower R S B]
    [AddCommGroup C] [Module R C] [Module S C] [IsScalarTower R S C]

/-- A short exact sequence over the smaller ring. -/
def restrict (s : Seq S A B C) : Seq R A B C where
  i := s.i.restrictScalars R
  p := s.p.restrictScalars R
  inj := s.inj
  surj := s.surj
  ex := s.ex
  left := isFiniteLength_restrictScalars hκ s.left
  mid := isFiniteLength_restrictScalars hκ s.mid
  right := isFiniteLength_restrictScalars hκ s.right

theorem restrict_join (s : Seq S A B C) (a : determinant S A) (c : determinant S C) :
    determinantRestrictScalarsEquiv hκ s.mid (s.join a c) =
      (s.restrict hκ).join (determinantRestrictScalarsEquiv hκ s.left a)
        (determinantRestrictScalarsEquiv hκ s.right c) :=
  determinantRestrictScalarsEquiv_exact hκ s.i s.p s.inj s.surj s.ex s.left s.mid s.right a c

end Seq

variable {P : Type u} [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]

theorem periodic_restrict_join (φ ψ : P →ₗ[S] P) (he : Function.Exact ψ φ)
    (h : IsFiniteLength S P) (a : determinant S (LinearMap.range ψ))
    (c : determinant S (LinearMap.range φ)) :
    determinantRestrictScalarsEquiv hκ h ((Seq.periodic φ ψ he h).join a c) =
      (Seq.periodic (φ.restrictScalars R) (ψ.restrictScalars R) he
        (isFiniteLength_restrictScalars hκ h)).join
          (determinantRestrictScalarsEquiv hκ (Seq.periodic φ ψ he h).left a)
          (determinantRestrictScalarsEquiv hκ (Seq.periodic φ ψ he h).right c) :=
  (Seq.periodic φ ψ he h).restrict_join hκ a c

/-- Restriction along a local map inducing an isomorphism on residue fields
transports the determinant of a finite-length exact periodic complex. -/
theorem periodic_restrict (φ ψ : P →ₗ[S] P) (he : Function.Exact φ ψ)
    (hf : Function.Exact ψ φ) (h : IsFiniteLength S P) :
    Units.map (RingEquiv.ofBijective (ResidueField.map (algebraMap R S)) hκ).symm.toMonoidHom
        (periodicDeterminant φ ψ he hf h) =
      periodicDeterminant (φ.restrictScalars R) (ψ.restrictScalars R) he hf
        (isFiniteLength_restrictScalars hκ h) := by
  apply eq_periodicDeterminant
  refine TensorProduct.ext' fun c a => ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
    LinearMap.smul_apply]
  obtain ⟨x, rfl⟩ := (determinantRestrictScalarsEquiv hκ (Seq.periodic ψ φ he h).left).surjective a
  obtain ⟨y, rfl⟩ := (determinantRestrictScalarsEquiv hκ (Seq.periodic φ ψ hf h).left).surjective c
  have e := congrArg (determinantRestrictScalarsEquiv hκ h)
    (Seq.periodic_compare φ ψ hf he h x y)
  rw [periodic_restrict_join, LinearEquiv.map_smulₛₗ, periodic_restrict_join,
    _root_.map_mul, _root_.map_pow, _root_.map_neg, _root_.map_one,
    moduleLength_restrictScalars hκ (Seq.periodic ψ φ he h).left,
    moduleLength_restrictScalars hκ (Seq.periodic φ ψ hf h).left] at e
  exact e

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Det
