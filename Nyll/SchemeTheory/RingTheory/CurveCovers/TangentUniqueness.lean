/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.PointDerivation
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Tangents to a family with formally unramified special fibre -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

variable {k A C S : Type*} [Field k] [CommRing A] [CommRing C] [CommRing S]
  [Algebra k A] [Algebra k C] [Algebra k S] [Algebra A C] [Algebra A S]
  [IsScalarTower k A C] [IsScalarTower k A S]
variable {T : Type*} [CommRing T] [Algebra k T]

omit [Algebra k A] [IsScalarTower k A S] in
/-- A point derivation on an unramified algebra vanishing on its base is zero,
including when the point takes values in a larger algebra. -/
lemma PointLeibniz.eq_zero_of_unramified [FormallyUnramified A S] {φ : S →ₐ[k] T}
    {d : S →ₗ[k] T} (h : PointLeibniz φ d) (ha : ∀ a : A, d (algebraMap A S a) = 0) :
    d = 0 := by
  let : Algebra S T := (φ : S →+* T).toAlgebra
  let : Algebra A T := ((φ : S →+* T).comp (algebraMap A S)).toAlgebra
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let D : Derivation A S T :=
    { toFun := d
      map_add' := d.map_add
      map_smul' := by
        intro a b
        rw [RingHom.id_apply, Algebra.smul_def, h, ha, mul_zero, add_zero, Algebra.smul_def]
        rfl
      map_one_eq_zero' := by simpa using ha 1
      leibniz' := by
        intro a b
        exact h a b }
  have : Subsingleton (Derivation A S T) :=
    (KaehlerDifferential.linearMapEquivDerivation A S).toEquiv.surjective.subsingleton
  ext x
  exact DFunLike.congr_fun (Subsingleton.elim D 0) x

/-- Two tangents with the same values on the base and the special fibre ideal
agree when the special fibre is unramified over the base. -/
theorem tangent_unique [FormallyUnramified A S] (ρ : C →ₐ[A] S) (hs : Function.Surjective ρ)
    (φ : S →ₐ[k] T) {d e : C →ₗ[k] T}
    (hd : PointLeibniz (φ.comp (ρ.restrictScalars k)) d)
    (he : PointLeibniz (φ.comp (ρ.restrictScalars k)) e)
    (ha : ∀ a : A, d (algebraMap A C a) = e (algebraMap A C a))
    (hi : ∀ c, ρ c = 0 → d c = e c) : d = e := by
  let f := (ρ.restrictScalars k).toLinearMap
  have hf : Function.Surjective f := hs
  have hker : LinearMap.ker f ≤ LinearMap.ker (d - e) := by
    intro c hc
    exact sub_eq_zero.mpr (hi c hc)
  let δ := (f.liftOfSurjective hf) ⟨d - e, hker⟩
  have hδ (c : C) : δ (ρ c) = d c - e c :=
    LinearMap.equivOfSurjective_apply hf hker
  have hL : PointLeibniz φ δ := by
    intro x y
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    rw [← map_mul, hδ, hδ, hδ, hd, he, mul_sub, mul_sub]
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
    abel
  have h0 : δ = 0 := hL.eq_zero_of_unramified (A := A) fun a ↦ by
    rw [← ρ.commutes, hδ, ha, sub_self]
  ext c
  apply sub_eq_zero.mp
  rw [← hδ, h0, LinearMap.zero_apply]

end Algebra.CurveCovers
