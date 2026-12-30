/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenBoundaryTriple

/-! # The three residues of a prime Milnor triple -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

variable {L : Type u} [Field L]

/-- A three-symbol over a field. -/
def triple (a b c : Lˣ) : K L 3 := prepend a (fieldPair b c)

theorem triple_cycle (a b c : Lˣ) : triple a b c = triple b c a := by
  unfold triple fieldPair
  rw [prepend_anti a b, prepend_anti a c, map_neg, neg_neg]

theorem triple_mul (a a' b c : Lˣ) :
    triple (a * a') b c = triple a b c + triple a' b c := prepend_mul _ _ _

theorem triple_symbol (a : Fin 3 → Lˣ) : symbol a = triple (a 0) (a 1) (a 2) := by
  rw [triple, fieldPair_eq, prepend_symbol]
  apply congrArg symbol
  funext i
  fin_cases i <;> rfl

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    {x y z : R} (hx : Prime x) (hy : Prime y) (hz : Prime z)

local notation "F" => FractionRing R
local notation "px" => primeDivisor hx
local notation "py" => primeDivisor hy
local notation "pz" => primeDivisor hz

attribute [local instance] dvr

theorem residueAt_triple (hxy : px ≠ py) (hxz : px ≠ pz) :
    residueAt px 1
      (triple (fractionUnit hx.ne_zero) (fractionUnit hy.ne_zero) (fractionUnit hz.ne_zero)) =
    pairOfGerms hx hy hz hxy hxz := by
  obtain ⟨b, hb, eb⟩ := local_fractionUnit px hy.ne_zero ((primeDivisor_ne_iff hy px).mp hxy.symm)
  obtain ⟨c, hc, ec⟩ := local_fractionUnit px hz.ne_zero ((primeDivisor_ne_iff hz px).mp hxz.symm)
  have e : DVR.unitInField (At px) F ∘ ![b, c] = ![fractionUnit hy.ne_zero,
      fractionUnit hz.ne_zero] := by
    funext i
    fin_cases i
    · exact hb
    · exact hc
  rw [triple, pairOfGerms, fieldPair_eq, fieldPair_eq, ← uniformizer_eq_fractionUnit hx,
    ← e, prepend_symbol, residueAt, tameResidue_uniformizer]
  apply congrArg symbol
  funext i
  fin_cases i
  · exact congrArg Additive.toMul eb
  · exact congrArg Additive.toMul ec

theorem residueAt_triple_elsewhere (q : HeightOnePrime R) (h : px ≠ q) (g : py ≠ q)
    (e : pz ≠ q) :
    residueAt q 1
      (triple (fractionUnit hx.ne_zero) (fractionUnit hy.ne_zero) (fractionUnit hz.ne_zero)) =
    0 := by
  obtain ⟨a, ha, _⟩ := local_fractionUnit q hx.ne_zero ((primeDivisor_ne_iff hx q).mp h)
  obtain ⟨b, hb, _⟩ := local_fractionUnit q hy.ne_zero ((primeDivisor_ne_iff hy q).mp g)
  obtain ⟨c, hc, _⟩ := local_fractionUnit q hz.ne_zero ((primeDivisor_ne_iff hz q).mp e)
  have ht : DVR.unitInField (At q) F ∘ ![a, b, c] =
      ![fractionUnit hx.ne_zero, fractionUnit hy.ne_zero, fractionUnit hz.ne_zero] := by
    funext i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have eq := triple_symbol ![fractionUnit hx.ne_zero, fractionUnit hy.ne_zero,
    fractionUnit hz.ne_zero]
  exact (congrArg (residueAt q 1) (eq.symm.trans (congrArg symbol ht.symm))).trans
    (tameResidue_units (At q) F ![a, b, c])

theorem residues_triple (hxy : px ≠ py) (hxz : px ≠ pz) (hyz : py ≠ pz) :
    residues R 1
      (triple (fractionUnit hx.ne_zero) (fractionUnit hy.ne_zero) (fractionUnit hz.ne_zero)) =
      single px 1 (pairOfGerms hx hy hz hxy hxz) +
        single py 1 (pairOfGerms hy hz hx hyz hxy.symm) +
        single pz 1 (pairOfGerms hz hx hy hxz.symm hyz.symm) := by
  refine DFinsupp.ext fun q => ?_
  rw [residues_apply, DFinsupp.add_apply, DFinsupp.add_apply]
  by_cases h : px = q
  · subst q
    rw [single_apply, single_apply_ne hxy.symm, single_apply_ne hxz.symm,
      add_zero, add_zero, residueAt_triple]
  by_cases g : py = q
  · subst q
    rw [single_apply_ne hxy, single_apply, single_apply_ne hyz.symm,
      zero_add, add_zero, triple_cycle, residueAt_triple]
  by_cases e : pz = q
  · subst q
    rw [single_apply_ne hxz, single_apply_ne hyz, single_apply,
      zero_add, zero_add, triple_cycle, triple_cycle, residueAt_triple]
  rw [single_apply_ne h, single_apply_ne g, single_apply_ne e, zero_add, zero_add]
  exact residueAt_triple_elsewhere hx hy hz q h g e

theorem boundary_residues_triple [IsLocalRing R] [IsNagataRing R]
    (hdim : ringKrullDim R = 2) (hxy : px ≠ py) (hxz : px ≠ pz) (hyz : py ≠ pz) :
    boundary hdim 1 (residues R 1
      (triple (fractionUnit hx.ne_zero) (fractionUnit hy.ne_zero) (fractionUnit hz.ne_zero))) =
      0 := by
  rw [residues_triple hx hy hz hxy hxz hyz, map_add, map_add, boundary_single, boundary_single,
    boundary_single]
  exact boundaryAt_pairOfGerms_cyclic hx hy hz hdim hxy hxz hyz

end AlgebraicGeometry.RingMilnor.Surface.Gersten
