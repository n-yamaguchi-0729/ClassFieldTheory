/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferSimple

/-!
# Base change in terms of primitive elements

The factors of the minimal polynomial can be represented by any family of
simple field extensions with the prescribed images of the generator.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow Stacks.Chow.MonicIrreducibleOfDegree

attribute [local instance] Ideal.Quotient.field

variable {F E : Type u} [Field F] [Field E] [Algebra F E] (b : PowerBasis F E)

variable {H : Type u} [Field H] (φ : F →+* H)

section Single

variable {L : Type u} [Field L] [Algebra H L] (c : PowerBasis H L) (ψ : E →+* L)
    (hc : (algebraMap H L).comp φ = ψ.comp (algebraMap F E)) (hg : ψ b.gen = c.gen)

local notation "p" => minpolyOfDegree F b.isIntegral_gen
local notation "q" => minpolyOfDegree H c.isIntegral_gen

include hc hg

theorem minpoly_dvd_map : minpoly H c.gen ∣ (minpoly F b.gen).map φ := by
  apply minpoly.dvd
  rw [← hg, ← Polynomial.map_aeval_eq_aeval_map hc, minpoly.aeval, map_zero]

theorem factorMap_quotEquiv (h : poly (q) ∣ (poly (p)).map φ) :
    (factorMap φ h).comp (quotEquiv b).toRingEquiv.toRingHom =
      (quotEquiv c).toRingEquiv.toRingHom.comp ψ := by
  apply RingHom.ext
  intro x
  obtain ⟨f, _, rfl⟩ := b.exists_eq_aeval x
  change factorMap φ h (quotEquiv b _) = quotEquiv c (ψ _)
  rw [quotEquiv_aeval, factorMap_poly, Polynomial.map_aeval_eq_aeval_map hc, hg, quotEquiv_aeval]

theorem transfer_factorMap (h : poly (q) ∣ (poly (p)).map φ) (x : MilnorKRing E) :
    simpleMilnorNorm (q) (milnorKRingMap (factorMap φ h)
      (milnorKRingMap (quotEquiv b).toRingEquiv.toRingHom x)) =
      transfer c (milnorKRingMap ψ x) := by
  rw [transfer_apply, milnorKRingMap_comp_apply, factorMap_quotEquiv b φ c ψ hc hg,
    milnorKRingMap_comp_apply]

theorem transfer_baseChange_single (h : minpoly H c.gen = (minpoly F b.gen).map φ)
    (x : MilnorKRing E) :
    milnorKRingMap φ (transfer b x) = transfer c (milnorKRingMap ψ x) := by
  rw [transfer_apply, simpleTransfer_baseChange_single φ (p) (q) h,
    transfer_factorMap b φ c ψ hc hg]

theorem transfer_baseChange_of_degree (h : Module.finrank H L = Module.finrank F E)
    (x : MilnorKRing E) :
    milnorKRingMap φ (transfer b x) = transfer c (milnorKRingMap ψ x) := by
  refine transfer_baseChange_single b φ c ψ hc hg ?_ x
  symm
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic c.isIntegral_gen)
    ((minpoly.monic b.isIntegral_gen).map _) (minpoly_dvd_map b φ c ψ hc hg) ?_
  rw [Polynomial.natDegree_map, b.natDegree_minpoly, c.natDegree_minpoly,
    ← b.finrank, ← c.finrank, h]

end Single

variable {ι : Type v} [Fintype ι] {L : ι → Type u} [∀ i, Field (L i)]
    [∀ i, Algebra H (L i)] (c : ∀ i, PowerBasis H (L i)) (ψ : ∀ i, E →+* L i)
    (hc : ∀ i, (algebraMap H (L i)).comp φ = (ψ i).comp (algebraMap F E))
    (hg : ∀ i, ψ i b.gen = (c i).gen)
    (hi : Function.Injective (fun i => minpoly H (c i).gen))
    (hs : ∀ m (r : MonicIrreducibleOfDegree H m), poly r ∣ (minpoly F b.gen).map φ →
      ∃ i, poly r = minpoly H (c i).gen)

include hc hg hi hs in
theorem transfer_baseChange (x : MilnorKRing E) :
    milnorKRingMap φ (transfer b x) =
      ∑ i, multiplicity (minpoly H (c i).gen) ((minpoly F b.gen).map φ) •
        transfer (c i) (milnorKRingMap (ψ i) x) := by
  have hd (i : ι) : poly (minpolyOfDegree H (c i).isIntegral_gen) ∣
      (poly (minpolyOfDegree F b.isIntegral_gen)).map φ :=
    minpoly_dvd_map b φ (c i) (ψ i) (hc i) (hg i)
  rw [transfer_apply, simpleTransfer_baseChange φ (minpolyOfDegree F b.isIntegral_gen)
    (fun i => minpolyOfDegree H (c i).isIntegral_gen) hi hd hs]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact congrArg (_ • ·) (transfer_factorMap b φ (c i) (ψ i) (hc i) (hg i) (hd i) x)

end AlgebraicGeometry.RingMilnor.BassTate
