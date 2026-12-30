/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferCompositum
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferMultiplicity

/-!
# Linearizing a symbol in a prime-degree extension

Each entry of a symbol is a polynomial of degree less than the prime
in one generator. A finite extension of coprime degree splits all these
polynomials simultaneously. For every compositum with this base the
symbol then lies in the subgroup controlled by the projection formula.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow Module

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
    (b : PowerBasis F E) {n : ℕ}

theorem exists_coprime_linearSymbols (hp : (finrank F E).Prime)
    (u : Fin (n + 1) → Eˣ) :
    ∃ (H : Type u) (_ : Field H) (_ : Algebra F H) (_ : FiniteDimensional F H),
      (finrank F E).Coprime (finrank F H) ∧
      ∀ {L : Type u} [Field L] [Algebra H L] (ψ : E →+* L),
        (algebraMap H L).comp (algebraMap F H) = ψ.comp (algebraMap F E) →
        map ψ (n + 1) (symbol u) ∈ linearSymbols H (ψ b.gen) n := by
  choose f hf hu using fun i => b.exists_eq_aeval (u i : E)
  obtain ⟨H, _, _, _, hd, hs⟩ := exists_split_family_coprime hp f fun i => b.finrank.symm ▸ hf i
  refine ⟨H, inferInstance, inferInstance, inferInstance, hd, ?_⟩
  intro L _ _ ψ hc
  rw [map_symbol]
  apply linearSymbols_symbol
  intro i
  apply mem_splitUnits_of_aeval H (ψ b.gen) (hs i)
  change ψ (u i : E) = _
  rw [hu i, Polynomial.map_aeval_eq_aeval_map hc]

theorem transfer_linearSymbols {f g : MilnorKRing E →+ MilnorKRing F}
    (hf : IsMilnorNorm F E f) (hg : IsMilnorNorm F E g) {a : E}
    {x : K E (n + 1)} (hx : x ∈ linearSymbols F a n) :
    f (toMilnorRing E (n + 1) x) = g (toMilnorRing E (n + 1) x) := by
  refine linearSymbols_ext (f.comp (toMilnorRing E (n + 1)))
    (g.comp (toMilnorRing E (n + 1))) ?_ hx
  intro u y
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, toMilnorRing_prepend,
    toMilnorRing_map, hf.map_mul_right, hg.map_mul_right, hf.map_symbol, hg.map_symbol]

theorem smul_transfer_eq_of_coprime [FiniteDimensional F E] (c : PowerBasis F E)
    {H : Type u} [Field H] [Algebra F H] [FiniteDimensional F H]
    (hd : (finrank F E).Coprime (finrank F H)) (x : K E (n + 1))
    (hx : ∀ {L : Type u} [Field L] [Algebra H L] (ψ : E →+* L),
        (algebraMap H L).comp (algebraMap F H) = ψ.comp (algebraMap F E) →
        map ψ (n + 1) x ∈ linearSymbols H (ψ b.gen) n) :
    finrank F H • transfer b (toMilnorRing E (n + 1) x) =
      finrank F H • transfer c (toMilnorRing E (n + 1) x) := by
  obtain ⟨L, _, _, _, ψ, hc, hr⟩ := exists_compositum_coprime b hd
  obtain ⟨d, hg⟩ := exists_powerBasis_coprime b hd ψ hc hr
  obtain ⟨e, hg'⟩ := exists_powerBasis_coprime c hd ψ hc hr
  have ht : milnorKRingMap (algebraMap F H) (transfer b (toMilnorRing E (n + 1) x)) =
      milnorKRingMap (algebraMap F H) (transfer c (toMilnorRing E (n + 1) x)) := by
    rw [transfer_baseChange_of_degree b _ d ψ hc hg hr,
      transfer_baseChange_of_degree c _ e ψ hc hg' hr, ← toMilnorRing_map]
    exact transfer_linearSymbols (isMilnorNorm_transfer d) (isMilnorNorm_transfer e) (hx ψ hc)
  have he := congrArg (milnorKNormRing F H) ht
  rw [milnorKNormRing_milnorKRingMap, milnorKNormRing_milnorKRingMap,
    natCast_zsmul, natCast_zsmul] at he
  exact he

end AlgebraicGeometry.RingMilnor.BassTate
