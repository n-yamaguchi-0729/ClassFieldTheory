/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Isolated points detected by derivations

The marking argument for covers uses algebras with several structure maps.
We keep the point explicit in the Leibniz rule, so that a change of point
does not introduce competing algebra instances.
-/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

variable {k R S : Type*} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- The Leibniz identity at a specified algebra homomorphism. -/
def PointLeibniz (φ : R →ₐ[k] S) (d : R →ₗ[k] S) : Prop :=
  ∀ x y, d (x * y) = φ x * d y + φ y * d x

/-- A derivation at a point annihilates the scalars. -/
lemma PointLeibniz.scalar {φ : R →ₐ[k] S} {d : R →ₗ[k] S} (hd : PointLeibniz φ d)
    (a : k) : d (algebraMap k R a) = 0 := by
  have h : d 1 = 0 := by simpa using (hd 1 1).symm
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]

/-- A rational point without nonzero tangent vectors. -/
def RigidPoint (φ : R →ₐ[k] k) : Prop :=
  ∀ d : R →ₗ[k] k, PointLeibniz φ d → d = 0

private lemma rigid_ker_idempotent {φ : R →ₐ[k] k} (h : RigidPoint φ) :
    IsIdempotentElem (RingHom.ker (φ : R →+* k)) := by
  let I := RingHom.ker (φ : R →+* k)
  refine le_antisymm Ideal.mul_le_left ?_
  intro x hx
  by_contra hn
  obtain ⟨f, hf, he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := (I * I).restrictScalars k) hn inferInstance
  let δ := LinearMap.id (R := k) (M := R) - (Algebra.linearMap k R).comp φ.toLinearMap
  have hδ (r : R) : δ r = r - algebraMap k R (φ r) := rfl
  have hi (r : R) : δ r ∈ I := by
    simp only [hδ, RingHom.mem_ker, RingHom.coe_coe, map_sub, AlgHom.commutes, algebraMap_self,
        RingHom.id_apply, sub_self, I]
  have hd : PointLeibniz φ (f.comp δ) := by
    intro a b
    have hz : f (δ a * δ b) = 0 := by
      change f (δ a * δ b) ∈ (⊥ : Submodule k k)
      rw [← he]
      exact ⟨_, Ideal.mul_mem_mul (hi a) (hi b), rfl⟩
    have eq : δ (a * b) = δ a * δ b + (φ a • δ b + φ b • δ a) := by
      simp only [hδ, map_mul, Algebra.smul_def]
      ring
    simp only [LinearMap.comp_apply, eq, map_add, hz, zero_add, map_smul, smul_eq_mul]
  apply hf
  have hfx := LinearMap.congr_fun (h _ hd) x
  have hx' : φ x = 0 := hx
  simpa [hδ, hx'] using hfx

private lemma rigid_ker_minimal [IsNoetherianRing R] {φ : R →ₐ[k] k} (h : RigidPoint φ) :
    RingHom.ker (φ : R →+* k) ∈ minimalPrimes R := by
  obtain ⟨e, he, hI⟩ := (Ideal.isIdempotentElem_iff_of_fg _ (IsNoetherian.noetherian _)).mp
    (rigid_ker_idempotent h)
  have hφ : φ e = 0 := RingHom.mem_ker.mp (hI.symm ▸ Submodule.mem_span_singleton_self e)
  refine ⟨⟨RingHom.ker_isPrime _, bot_le⟩, ?_⟩
  intro J hJ hj
  have hz : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  rw [hI]
  apply (Ideal.span_singleton_le_iff_mem J).mpr
  refine (hJ.1.mem_or_mem (hz ▸ J.zero_mem : e * (1 - e) ∈ J)).resolve_right ?_
  intro h'
  simpa [RingHom.mem_ker, hφ] using hj h'

/-- A noetherian algebra has finitely many rigid rational points. -/
theorem finite_rigidPoint (k R : Type*) [Field k] [CommRing R] [Algebra k R]
    [IsNoetherianRing R] : Set.Finite {φ : R →ₐ[k] k | RigidPoint φ} := by
  apply Set.Finite.of_injOn (f := fun φ : R →ₐ[k] k ↦ RingHom.ker (φ : R →+* k))
    (fun _ h ↦ rigid_ker_minimal h) _ (minimalPrimes.finite_of_isNoetherianRing R)
  intro φ _ ψ _ he
  dsimp only at he
  ext x
  have hx : x - algebraMap k R (φ x) ∈ RingHom.ker (ψ : R →+* k) := by
    rw [← he, RingHom.mem_ker]
    simp only [RingHom.coe_coe, map_sub, AlgHom.commutes, algebraMap_self, RingHom.id_apply,
        sub_self]
  symm
  simpa [RingHom.mem_ker, sub_eq_zero] using hx

end Algebra.CurveCovers
