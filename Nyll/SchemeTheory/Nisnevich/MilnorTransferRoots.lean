/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferStep

/-!
# Conjugate roots counted with multiplicity

A multiset of embeddings, with repetitions allowed, computes the transfer
whenever the corresponding product gives the minimal polynomial. This
keeps track of conjugates that coalesce after passing to a residue field.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow Stacks.Chow.MonicIrreducibleOfDegree

open Polynomial

variable {F E : Type u} [Field F] [Field E] [Algebra F E] (b : PowerBasis F E)

variable {H : Type u} [Field H] [Algebra F H]

variable [FiniteDimensional F E]

theorem roots_map_minpoly :
    ((minpoly F b.gen).map (algebraMap F H)).roots =
      genMultiplicity b • (Finset.univ : Finset (E →ₐ[F] H)).val.map (fun σ => σ b.gen) := by
  classical
  have hi : Function.Injective (fun σ : E →ₐ[F] H => σ b.gen) := fun _ _ h => b.algHom_ext h
  have hz := ((minpoly.monic b.isIntegral_gen).map (algebraMap F H)).ne_zero
  apply Multiset.ext.mpr
  intro a
  rw [Multiset.count_nsmul]
  by_cases ha : aeval a (minpoly F b.gen) = 0
  · let σ := b.lift a ha
    have he : σ b.gen = a := b.lift_gen a ha
    rw [← he, Multiset.count_map_eq_count' _ _ hi,
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ _),
      mul_one, count_roots, rootMultiplicity_eq_multiplicity, ite_eq_right hz,
      ← multiplicity_embedding b σ, minpoly_selfBasis]
  · have hl : a ∉ ((minpoly F b.gen).map (algebraMap F H)).roots := by
      rw [mem_roots hz, IsRoot.def, eval_map_algebraMap]
      exact ha
    have hr : a ∉ (Finset.univ : Finset (E →ₐ[F] H)).val.map (fun σ => σ b.gen) := by
      intro h
      obtain ⟨σ, _, rfl⟩ := Multiset.mem_map.mp h
      exact ha (by rw [aeval_algHom_apply, minpoly.aeval, map_zero])
    rw [Multiset.count_eq_zero_of_notMem hl, Multiset.count_eq_zero_of_notMem hr, mul_zero]

theorem minpoly_eq_prod_conjugates
    (hs : ((minpoly F b.gen).map (algebraMap F H)).Splits) :
    (minpoly F b.gen).map (algebraMap F H) =
      (∏ σ : E →ₐ[F] H, (X - C (σ b.gen))) ^ genMultiplicity b := by
  rw [hs.eq_prod_roots_of_monic ((minpoly.monic b.isIntegral_gen).map _), roots_map_minpoly,
    Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_map]
  rfl

theorem transfer_of_conjugates {ι : Type v} [Fintype ι] (σ : ι → E →ₐ[F] H) (m : ℕ)
    (h : (minpoly F b.gen).map (algebraMap F H) =
      (∏ i, (X - C (σ i b.gen))) ^ m) (x : MilnorKRing E) :
    milnorKRingMap (algebraMap F H) (transfer b x) =
      m • ∑ i, milnorKRingMap (σ i).toRingHom x := by
  have hs : ((minpoly F b.gen).map (algebraMap F H)).Splits := by
    rw [h]
    exact (Splits.prod fun i _ => Splits.X_sub_C _).pow _
  have hi : Function.Injective (fun τ : E →ₐ[F] H => τ b.gen) := fun _ _ h => b.algHom_ext h
  have he : genMultiplicity b • (Finset.univ : Finset (E →ₐ[F] H)).val =
      m • (Finset.univ : Finset ι).val.map σ := by
    apply Multiset.map_injective hi
    rw [Multiset.map_nsmul, ← roots_map_minpoly, h, roots_pow, Multiset.map_nsmul,
      Multiset.map_map]
    have hr := roots_multiset_prod_X_sub_C
      ((Finset.univ : Finset ι).val.map (fun i => σ i b.gen))
    rw [Multiset.map_map] at hr
    exact congrArg (m • ·) hr
  have ht := congrArg (fun t : Multiset (E →ₐ[F] H) =>
    (t.map fun τ => milnorKRingMap τ.toRingHom x).sum) he
  rw [Multiset.map_nsmul, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.sum_nsmul, Multiset.map_map] at ht
  rw [transfer_splitting b hs]
  exact ht

end AlgebraicGeometry.RingMilnor.BassTate
