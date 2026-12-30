/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenOrder

/-! # Lifting symbols with prescribed support

For a prime distinct from the regular parameter, lift each symbol entry
using only earlier divisors. Prepending a prime equation then lifts the
entire symbol, with no extra residues except at those earlier divisors.
-/

@[expose] public section

noncomputable section

universe u

open Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [UniqueFactorizationMonoid R] (f : ParameterFlag R) (hdim : ringKrullDim R = 2)
    (p : HeightOnePrime R) (hp : p ≠ f.branch)

local notation "F" => FractionRing R

attribute [local instance] dvr

include hdim hp

theorem exists_earlier_unit (a : (Kappa p)ˣ) :
    ∃ u : (At p)ˣ, DVR.residueUnit (At p) u = a ∧
      ∀ q : HeightOnePrime R, ¬ Earlier f q p →
        ∃ v : (At q)ˣ, DVR.unitInField (At q) F v = DVR.unitInField (At p) F u := by
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_germ_sub p (Additive.ofMul a)
  obtain ⟨c, hc, ec, hc'⟩ := exists_earlier_germ f hdim p hp x hx
  obtain ⟨d, hd, ed, hd'⟩ := exists_earlier_germ f hdim p hp y hy
  have hc₀ : c ≠ 0 := fun e => hc (e ▸ p.val.asIdeal.zero_mem)
  have hd₀ : d ≠ 0 := fun e => hd (e ▸ p.val.asIdeal.zero_mem)
  obtain ⟨v, hv, ev⟩ := local_fractionUnit p hc₀ hc
  obtain ⟨w, hw, ew⟩ := local_fractionUnit p hd₀ hd
  refine ⟨v / w, ?_, fun q hq => ?_⟩
  · apply Additive.ofMul.injective
    rw [map_div, ofMul_div, ev, ew, ec, ed, hxy]
  · obtain ⟨v', hv', _⟩ := local_fractionUnit q hc₀ (fun h => hq (hc' q h))
    obtain ⟨w', hw', _⟩ := local_fractionUnit q hd₀ (fun h => hq (hd' q h))
    exact ⟨v' / w', by rw [map_div, map_div, hv, hw, hv', hw']⟩

theorem exists_earlier_symbol {n : ℕ} (a : Fin (n + 1) → (Kappa p)ˣ) :
    ∃ z : K F (n + 2), residues R n z p = symbol a ∧
      ∀ q : HeightOnePrime R, q ≠ p → ¬ Earlier f q p → residues R n z q = 0 := by
  obtain ⟨b, hb, rfl⟩ := exists_primeDivisor p
  choose u hu hv using fun i => exists_earlier_unit f hdim _ hp (a i)
  have hπ := primeDivisor_uniformizer hb
  let g := DVR.unitInField (At (primeDivisor hb)) F
  refine ⟨symbol (Fin.cons (DVR.uniformizer F hπ) (g ∘ u)), ?_, fun q hq hq' => ?_⟩
  · exact (tameResidue_uniformizer F hπ u).trans (congrArg symbol (funext hu))
  · obtain ⟨c, hc, _⟩ := local_fractionUnit q hb.ne_zero ((primeDivisor_ne_iff hb q).mp hq.symm)
    choose v ev using fun i => hv i q hq'
    have he : DVR.unitInField (At q) F ∘ Fin.cons c v =
        Fin.cons (DVR.uniformizer F hπ) (g ∘ u) := by
      rw [Fin.comp_cons, uniformizer_eq_fractionUnit hb, hc]
      exact congrArg (Fin.cons _) (funext ev)
    rw [← he]
    exact tameResidue_units (At q) F (Fin.cons c v)

end AlgebraicGeometry.RingMilnor.Surface.Gersten
