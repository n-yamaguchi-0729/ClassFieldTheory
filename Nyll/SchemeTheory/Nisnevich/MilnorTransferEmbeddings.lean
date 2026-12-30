/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferAdjoin

/-!
# The transfer over a splitting field

Every factor is linear after passing to a splitting field. Its transfer
is the identity and its multiplicity is the multiplicity at the original
generator. Thus the resulting formula sums over field embeddings, with
a common weight that also covers inseparability.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow Stacks.Chow.MonicIrreducibleOfDegree

open Polynomial

variable {F E : Type u} [Field F] [Field E] [Algebra F E] (b : PowerBasis F E)

variable {H : Type u} [Field H] [Algebra F H]

/-- A prescribed generator of the trivial extension. -/
def selfBasis (a : H) : PowerBasis H H :=
  PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral a)
    (top_unique fun x _ => IntermediateField.algebraMap_mem _ x)

theorem selfBasis_gen (a : H) : (selfBasis a).gen = a := by
  unfold selfBasis
  rw [PowerBasis.ofAdjoinSimpleEqTop_gen]

theorem minpoly_selfBasis (a : H) :
    minpoly H (selfBasis a).gen = X - C a := by
  rw [selfBasis_gen, minpoly.eq_X_sub_C']

theorem minpoly_selfBasis_injective :
    Function.Injective (fun σ : E →ₐ[F] H => minpoly H (selfBasis (σ b.gen)).gen) := by
  intro σ τ h
  dsimp only at h
  rw [minpoly_selfBasis, minpoly_selfBasis] at h
  exact b.algHom_ext (C_injective (sub_right_inj.mp h))

variable (hs : ((minpoly F b.gen).map (algebraMap F H)).Splits)

include hs in
theorem exists_embedding_of_factor (m : ℕ) (r : MonicIrreducibleOfDegree H m)
    (h : poly r ∣ (minpoly F b.gen).map (algebraMap F H)) :
    ∃ σ : E →ₐ[F] H, poly r = minpoly H (selfBasis (σ b.gen)).gen := by
  have hr := hs.of_dvd ((minpoly.monic b.isIntegral_gen).map _).ne_zero h
  obtain ⟨a, ha⟩ := hr.exists_eval_eq_zero (degree_pos_of_irreducible (irreducible r)).ne'
  have hd : X - C a ∣ poly r := dvd_iff_isRoot.mpr ha
  have he : aeval a (minpoly F b.gen) = 0 := by
    rw [← eval_map_algebraMap]
    exact dvd_iff_isRoot.mp (hd.trans h)
  refine ⟨b.lift a he, ?_⟩
  rw [minpoly_selfBasis, PowerBasis.lift_gen]
  exact eq_of_monic_of_associated (monic r) (monic_X_sub_C a)
    ((irreducible_X_sub_C a).associated_of_dvd (irreducible r) hd).symm

/-- Multiplicity of the generator as a root over its own field. -/
def genMultiplicity : ℕ :=
  rootMultiplicity b.gen ((minpoly F b.gen).map (algebraMap F E))

theorem multiplicity_embedding (σ : E →ₐ[F] H) :
    multiplicity (minpoly H (selfBasis (σ b.gen)).gen)
      ((minpoly F b.gen).map (algebraMap F H)) = genMultiplicity b := by
  classical
  have he : σ.toRingHom.comp (algebraMap F E) = algebraMap F H := RingHom.ext σ.commutes
  have hz := ((minpoly.monic b.isIntegral_gen).map (algebraMap F H)).ne_zero
  rw [minpoly_selfBasis, genMultiplicity, eq_rootMultiplicity_map σ.toRingHom.injective,
    map_map, he, rootMultiplicity_eq_multiplicity, ite_eq_right hz]
  rfl

include hs in
theorem transfer_splitting [FiniteDimensional F E] (x : MilnorKRing E) :
    milnorKRingMap (algebraMap F H) (transfer b x) =
      genMultiplicity b • ∑ σ : E →ₐ[F] H, milnorKRingMap σ.toRingHom x := by
  have hc (σ : E →ₐ[F] H) :
      (algebraMap H H).comp (algebraMap F H) = σ.toRingHom.comp (algebraMap F E) :=
    RingHom.ext fun a => (σ.commutes a).symm
  rw [transfer_baseChange b (algebraMap F H) (L := fun _ : E →ₐ[F] H => H)
    (fun σ => selfBasis (σ b.gen)) (fun σ => σ.toRingHom) hc
    (fun σ => (selfBasis_gen _).symm) (minpoly_selfBasis_injective b)
    (exists_embedding_of_factor b hs), Finset.smul_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [multiplicity_embedding, transfer_self]

end AlgebraicGeometry.RingMilnor.BassTate
