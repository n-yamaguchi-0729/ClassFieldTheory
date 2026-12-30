/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.ChartTable
public import Nyll.SchemeTheory.RingTheory.CurveCovers.FreeTangent

/-! # Relative tangents of simultaneous families -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

variable {k I κ : Type*} [Field k] {S : I → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra k (S i)]
variable {e : ∀ i, Module.Basis κ k (S i)} {R : Subalgebra k (I → k)}
  {C : Subalgebra k (∀ i, S i)} (H : IsFrame e R C)
variable {A : Type*} [CommRing A] [Algebra k A] [∀ i, Algebra A (S i)]
  [∀ i, IsScalarTower k A (S i)]

/-- A family over a fixed base. -/
def HasBase (A : Type*) [CommRing A] [Algebra k A]
    [∀ i, Algebra A (S i)] [∀ i, IsScalarTower k A (S i)]
    (C : Subalgebra k (∀ i, S i)) : Prop := ∀ a : A, fromBase (k := k) S a ∈ C

/-- Image of a fixed base section in a family. -/
def HasBase.inc (h : HasBase A C) : A →ₐ[k] C := (fromBase S).codRestrict C h

/-- Derivation induced by moving a point of the parameter space, with the
coordinates on the base curve held fixed. -/
structure RelativeTangent (H : IsFrame e R C) (h : HasBase A C) (i : I) (d : R →ₗ[k] k) where
  /-- Values of the tangent. -/
  D : C →ₗ[k] S i
  /-- Derivation at the given fibre. -/
  leibniz : PointLeibniz (special C i) D
  /-- The base is constant. -/
  base (a : A) : D (h.inc a) = 0
  /-- Action on the parameters. -/
  param (r : R) : D (H.params r) = algebraMap k (S i) (d r)

/-- Existence of a relative tangent. -/
theorem IsFrame.has_tangent (h : HasBase A C) (i : I) [FormallySmooth A (S i)]
    {d : R →ₗ[k] k} (hd : PointLeibniz (point R i) d) : Nonempty (RelativeTangent H h i d) := by
  let : Algebra R C := (H.params : R →+* C).toAlgebra
  have : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq' H.params.comp_algebraMap.symm
  let : Algebra A C := (h.inc : A →+* C).toAlgebra
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq' h.inc.comp_algebraMap.symm
  let ρ : C →ₐ[A] S i := { (special C i).toRingHom with commutes' := fun _ ↦ rfl }
  obtain ⟨F⟩ := H.free (fun _ ↦ rfl) i
  obtain ⟨D, hD, ha, hr⟩ := variation_exists ρ F hd
  exact ⟨D, hD, ha, hr⟩

include H in
/-- Uniqueness after evaluation in any target, including the generic field
and the residue fields at markings. -/
theorem IsFrame.tangent_ext (h : HasBase A C) (i : I) [FormallyUnramified A (S i)]
    {U : Type*} [CommRing U] [Algebra k U] (ψ : S i →ₐ[k] U) {D E : C →ₗ[k] U}
    (hD : PointLeibniz (ψ.comp (special C i)) D)
    (hE : PointLeibniz (ψ.comp (special C i)) E)
    (ha : ∀ a : A, D (h.inc a) = E (h.inc a))
    (hr : ∀ r : R, D (H.params r) = E (H.params r)) : D = E := by
  let : Algebra R C := (H.params : R →+* C).toAlgebra
  have : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq' H.params.comp_algebraMap.symm
  let : Algebra A C := (h.inc : A →+* C).toAlgebra
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq' h.inc.comp_algebraMap.symm
  let ρ : C →ₐ[A] S i := { (special C i).toRingHom with commutes' := fun _ ↦ rfl }
  obtain ⟨F⟩ := H.free (fun _ ↦ rfl) i
  exact variation_unique ρ F ψ hD hE ha hr

/-- Postcomposition with a homomorphism of target algebras. -/
lemma PointLeibniz.map {U V : Type*} [CommRing U] [CommRing V] [Algebra k U] [Algebra k V]
    {φ : U →ₐ[k] V} {D : U →ₗ[k] V} (h : PointLeibniz φ D)
    {T : Type*} [CommRing T] [Algebra k T] (ψ : V →ₐ[k] T) :
    PointLeibniz (ψ.comp φ) (ψ.toLinearMap.comp D) := by
  intro x y
  simp only [LinearMap.comp_apply, AlgHom.comp_apply, AlgHom.toLinearMap_apply,
    h x y, map_add, map_mul]

end Algebra.CurveCovers
