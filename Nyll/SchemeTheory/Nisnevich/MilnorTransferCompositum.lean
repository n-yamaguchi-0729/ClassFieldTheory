/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferCoprime

/-!
# Coprime scalar extensions of simple field extensions

The tower law forces every root of the original minimal polynomial
to have the same degree over the new base. This applies to each power
basis in a single compositum, without choosing compatible roots twice.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Polynomial IntermediateField Module

variable {F E H : Type u} [Field F] [Field E] [Field H] [Algebra F E] [Algebra F H]
    (b : PowerBasis F E)
    (hd : (finrank F E).Coprime (finrank F H))

section Adjoin

variable {L : Type u} [Field L] [Algebra H L] {a : L}
    (ha : aeval a ((minpoly F b.gen).map (algebraMap F H)) = 0)

include ha in
theorem adjoin_root_aeval [Algebra F H⟮a⟯] [IsScalarTower F H H⟮a⟯] :
    aeval (AdjoinSimple.gen H a) (minpoly F b.gen) = 0 := by
  rw [← aeval_map_algebraMap H]
  apply (H⟮a⟯).val.injective
  change (H⟮a⟯).val _ = (H⟮a⟯).val 0
  rw [map_zero, ← aeval_algHom_apply (H⟮a⟯).val]
  exact ha

include hd ha in
theorem adjoin_finrank_coprime : finrank H H⟮a⟯ = finrank F E := by
  have hn := ((minpoly.monic b.isIntegral_gen).map (algebraMap F H)).ne_zero
  have hi : _root_.IsIntegral H a := IsAlgebraic.isIntegral ⟨_, hn, ha⟩
  apply Nat.le_antisymm
  · rw [adjoin.finrank hi, b.finrank, ← b.natDegree_minpoly,
      ← natDegree_map (f := algebraMap F H)]
    exact natDegree_le_of_dvd (minpoly.dvd H a ha) hn
  · let := adjoin.finiteDimensional hi
    let := ((algebraMap H H⟮a⟯).comp (algebraMap F H)).toAlgebra
    let : IsScalarTower F H H⟮a⟯ := IsScalarTower.of_algebraMap_eq' rfl
    let φ := b.lift (AdjoinSimple.gen H a) (adjoin_root_aeval b ha)
    let := φ.toRingHom.toAlgebra
    let := IsScalarTower.of_algHom φ
    apply Nat.le_of_dvd finrank_pos
    rw [← hd.dvd_mul_left, finrank_mul_finrank, ← finrank_mul_finrank F E H⟮a⟯]
    exact dvd_mul_right _ _

end Adjoin

include hd b

theorem exists_compositum_coprime [FiniteDimensional F E] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra H L) (_ : FiniteDimensional H L)
      (ψ : E →+* L), (algebraMap H L).comp (algebraMap F H) = ψ.comp (algebraMap F E) ∧
        finrank H L = finrank F E := by
  let f := (minpoly F b.gen).map (algebraMap F H)
  have hpos : 0 < f.natDegree := by
    unfold f
    rw [natDegree_map, b.natDegree_minpoly, ← b.finrank]
    exact finrank_pos
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure H) f
    (degree_ne_of_natDegree_ne hpos.ne')
  let := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := H) a)
  let := ((algebraMap H H⟮a⟯).comp (algebraMap F H)).toAlgebra
  let : IsScalarTower F H H⟮a⟯ := IsScalarTower.of_algebraMap_eq' rfl
  let ψ := b.lift (AdjoinSimple.gen H a) (adjoin_root_aeval b ha)
  exact ⟨H⟮a⟯, inferInstance, inferInstance, inferInstance, ψ.toRingHom,
    RingHom.ext fun x => (ψ.commutes x).symm, adjoin_finrank_coprime b hd ha⟩

theorem exists_powerBasis_coprime {L : Type u} [Field L] [Algebra H L] [FiniteDimensional H L]
    (ψ : E →+* L) (hc : (algebraMap H L).comp (algebraMap F H) = ψ.comp (algebraMap F E))
    (hr : finrank H L = finrank F E) : ∃ c : PowerBasis H L, ψ b.gen = c.gen := by
  have ha : aeval (ψ b.gen) ((minpoly F b.gen).map (algebraMap F H)) = 0 := by
    rw [← map_aeval_eq_aeval_map hc, minpoly.aeval, map_zero]
  have ht : H⟮ψ b.gen⟯ = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_le le_top
    rw [finrank_top', hr, adjoin_finrank_coprime b hd ha]
  refine ⟨PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral _) ht, ?_⟩
  rw [PowerBasis.ofAdjoinSimpleEqTop_gen]

end AlgebraicGeometry.RingMilnor.BassTate
