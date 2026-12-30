/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferPrime

/-!
# Simple steps in the chosen Milnor norm tower

A nontrivial tower starts with an explicit transfer. For prime degree
the remaining step is an isomorphism. With normality, independence of
the generator identifies this map with any prescribed power-basis
transfer in every weight.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow Module

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
    (b : PowerBasis F E) {n : ℕ}

open IntermediateField

theorem transfer_map_equiv {L : Type u} [Field L] [Algebra F L] (e : E ≃ₐ[F] L)
    (x : MilnorKRing E) :
    transfer (b.map e) (milnorKRingMap e.toRingEquiv.toRingHom x) = transfer b x := by
  have h := transfer_baseChange_of_degree b (RingHom.id F) (b.map e)
    e.toRingEquiv.toRingHom (RingHom.ext fun a => (e.commutes a).symm)
    rfl e.toLinearEquiv.finrank_eq.symm x
  rw [milnorKRingMap_id_apply] at h
  exact h.symm

theorem transfer_comp_bijective {L : Type u} [Field L] [Algebra E L] [Algebra F L]
    [IsScalarTower F E L] [FiniteDimensional E L] (h : Function.Bijective (algebraMap E L)) :
    (transfer b).comp (milnorKNormRing E L) =
      transfer (b.map (AlgEquiv.ofBijective (IsScalarTower.toAlgHom F E L) h)) := by
  let e := AlgEquiv.ofBijective (IsScalarTower.toAlgHom F E L) h
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.comp_apply, milnorKNormRing_of_bijective h]
  have he := transfer_map_equiv b e (milnorKRingMap e.symm.toRingEquiv.toRingHom x)
  have hi : e.toRingEquiv.toRingHom.comp e.symm.toRingEquiv.toRingHom = RingHom.id L :=
    RingHom.ext e.apply_symm_apply
  rw [milnorKRingMap_comp_apply, hi, milnorKRingMap_id_apply] at he
  exact he.symm

variable [FiniteDimensional F E]

theorem exists_transfer_step (h : finrank F E ≠ 1) :
    ∃ (a : E) (_ : a ∉ Set.range (algebraMap F E)) (ha : _root_.IsIntegral F a),
      milnorKNormRing F E =
        (transfer (adjoin.powerBasis ha)).comp (milnorKNormRing F⟮a⟯ E) := by
  have he : ∃ a : E, a ∉ Set.range (algebraMap F E) := by
    by_contra hn
    have hb := bijective_algebraMap_of_forall hn
    apply h
    rw [← (AlgEquiv.ofBijective (Algebra.ofId F E) hb).toLinearEquiv.finrank_eq, finrank_self]
  refine ⟨he.choose, he.choose_spec, Algebra.IsIntegral.isIntegral _, ?_⟩
  rw [transfer_adjoin, milnorKNormRing, milnorKNormAux, dite_eq_left he]
  rfl

theorem exists_transfer_of_prime (hp : (finrank F E).Prime) :
    ∃ c : PowerBasis F E, milnorKNormRing F E = transfer c := by
  obtain ⟨a, ha, hi, he⟩ := exists_transfer_step hp.ne_one
  have ht : F⟮a⟯ = ⊤ := by
    rcases (IntermediateField.isSimpleOrder_of_finrank_prime F E hp).eq_bot_or_eq_top F⟮a⟯
      with h | h
    · exact (ha (IntermediateField.mem_bot.mp (adjoin_simple_eq_bot_iff.mp h))).elim
    · exact h
  have hb : Function.Bijective (algebraMap F⟮a⟯ E) := by
    refine ⟨(algebraMap F⟮a⟯ E).injective, fun x => ?_⟩
    exact ⟨⟨x, by rw [ht]; trivial⟩, rfl⟩
  rw [he, transfer_comp_bijective _ hb]
  exact ⟨_, rfl⟩

theorem milnorKNormRing_eq_transfer [Normal F E] (hp : (finrank F E).Prime) :
    milnorKNormRing F E = transfer b := by
  obtain ⟨c, hc⟩ := exists_transfer_of_prime hp
  exact hc.trans (transfer_eq_of_prime c hp b)

end AlgebraicGeometry.RingMilnor.BassTate
