/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.TangentUniqueness
public import Nyll.SchemeTheory.RingTheory.CurveCovers.TangentLifting
public import Nyll.SchemeTheory.RingTheory.CurveCovers.FreeFibre
public import Mathlib.RingTheory.Etale.Basic

/-! # Extension of derivations through a free family of affine covers -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

variable {k A C S : Type*} [Field k] [CommRing A] [CommRing C] [CommRing S]
  [Algebra k A] [Algebra k C] [Algebra k S] [Algebra A C] [Algebra A S]
  [IsScalarTower k A C] [IsScalarTower k A S]
variable {R ι : Type*} [CommRing R] [Algebra k R] [Algebra R C] [IsScalarTower k R C]
  {φ : R →ₐ[k] k} (ρ : C →ₐ[A] S) (F : FreeFibre ι φ (ρ.restrictScalars k))
include F

/-- Extend a parameter derivation to the family, keeping the base of the
cover fixed. Formal smoothness is only required on the specified fibre. -/
theorem variation_exists [FormallySmooth A S] {d : R →ₗ[k] k} (hd : PointLeibniz φ d) :
    ∃ D : C →ₗ[k] S, PointLeibniz (ρ.restrictScalars k) D ∧
      (∀ a : A, D (algebraMap A C a) = 0) ∧
      (∀ r : R, D (algebraMap R C r) = algebraMap k S (d r)) := by
  obtain ⟨D, hD, ha, hi⟩ := tangent_lift ρ F.surjective (F.vary d) (F.vary_mul hd)
  refine ⟨D, hD, ha, fun r ↦ ?_⟩
  let s := r - algebraMap k R (φ r)
  have hs : φ s = 0 := by
      simp only [map_sub, AlgHom.commutes, algebraMap_self, RingHom.id_apply, sub_self, s]
  have hz : ρ (algebraMap R C s) = 0 := by
    rw [← AlgHom.restrictScalars_apply k, F.scalar, hs, map_zero]
  have h₁ : D (algebraMap R C s) = D (algebraMap R C r) := by
    rw [show s = r - algebraMap k R (φ r) from rfl, map_sub,
      ← IsScalarTower.algebraMap_apply k R C, map_sub, hD.scalar, sub_zero]
  have h₂ : d s = d r := by simp only [map_sub, hd.scalar, sub_zero, s]
  rw [← h₁, hi _ hz, Algebra.algebraMap_eq_smul_one, F.vary_smul hd _ hs, map_one,
    h₂, Algebra.algebraMap_eq_smul_one]

omit [IsScalarTower k R C] in
/-- After any extension of the target, two relative tangents agreeing on
parameters agree everywhere if the special fibre is formally unramified. -/
theorem variation_unique [FormallyUnramified A S]
    {T : Type*} [CommRing T] [Algebra k T] (ψ : S →ₐ[k] T) {D E : C →ₗ[k] T}
    (hD : PointLeibniz (ψ.comp (ρ.restrictScalars k)) D)
    (hE : PointLeibniz (ψ.comp (ρ.restrictScalars k)) E)
    (ha : ∀ a : A, D (algebraMap A C a) = E (algebraMap A C a))
    (hr : ∀ r : R, D (algebraMap R C r) = E (algebraMap R C r)) : D = E := by
  refine tangent_unique ρ F.surjective ψ hD hE ha ?_
  intro c hc
  have hz (i : ι) : (ρ.restrictScalars k) (algebraMap R C (F.b.repr c i)) = 0 := by
    rw [F.scalar, ← F.coord, AlgHom.restrictScalars_apply, hc, map_zero]
    exact map_zero _
  rw [← F.b.linearCombination_repr c, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def, hD, hE, hr, AlgHom.comp_apply, hz, map_zero, zero_mul, zero_mul]

end Algebra.CurveCovers
