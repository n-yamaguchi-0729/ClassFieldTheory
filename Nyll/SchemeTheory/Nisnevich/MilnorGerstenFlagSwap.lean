/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenFlagSymbols

/-! # Interchanging two regular parameters in the Gersten cokernel

The residue of the rational symbol with the two parameters first is the
difference of the representatives of the two flag classes. This computes the
change of flag without any assumption on the second differential.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (f g : ParameterFlag R) {n : ℕ}

theorem flagPair_swap (ht : f.t = g.s) (hs : g.t = f.s) (z : K R n) :
    flagPair f z = -flagPair g z := by
  cases f
  cases g
  dsimp only at ht hs
  subst_vars
  exact prepend_anti _ _ _

attribute [local instance] dvr

private theorem residueAt_flagPair_eq_zero [IsIntegrallyClosed R] {p : HeightOnePrime R}
    (ht : f.branch ≠ p) (hs : f.s ∉ p.val.asIdeal) (z : K R n) :
    residueAt p n (flagPair f z) = 0 := by
  obtain ⟨v, hv, _⟩ := local_fractionUnit p f.ht.ne_zero ((primeDivisor_ne_iff f.ht p).mp ht)
  have hs' : f.s ≠ 0 := fun h => hs (h ▸ Ideal.zero_mem _)
  obtain ⟨w, hw, _⟩ := local_fractionUnit p hs' hs
  let a := map (algebraMap R (At p)) n z
  have e : map (algebraMap (At p) (FractionRing R)) (n + 2) (prepend v (prepend w a)) =
      flagPair f z := by
    dsimp only [DVR.unitInField] at hv hw
    rw [map_prepend, map_prepend, hv, hw, flagPair,
      IsScalarTower.algebraMap_eq R (At p) (FractionRing R), map_comp]
    rfl
  rw [← e]
  exact tameResidue_map (At p) (FractionRing R) _

theorem residues_flagPair [IsIntegrallyClosed R] (ht : f.t = g.s) (hs : g.t = f.s) (z : K R n) :
    residues R n (flagPair f z) =
      single f.branch n (flagTerm f z) - single g.branch n (flagTerm g z) := by
  have ne : f.branch ≠ g.branch :=
    (primeDivisor_ne_iff f.ht _).mpr (ht.symm ▸ g.s_notMem)
  apply DFinsupp.ext
  intro p
  rw [residues_apply, DFinsupp.sub_apply]
  by_cases e : f.branch = p
  · subst p
    rw [residueAt_flagPair, single_apply, single_apply_ne ne.symm, sub_zero]
  by_cases d : g.branch = p
  · subst p
    rw [flagPair_swap f g ht hs, map_neg, residueAt_flagPair, single_apply_ne ne,
      single_apply, zero_sub]
  rw [single_apply_ne e, single_apply_ne d, sub_zero]
  exact residueAt_flagPair_eq_zero f e (hs ▸ (primeDivisor_ne_iff g.ht p).mp d) z

variable [IsLocalRing R] [UniqueFactorizationMonoid R]

theorem flagClass_swap (ht : f.t = g.s) (hs : g.t = f.s) (n : ℕ) :
    flagClass f n = flagClass g n := by
  apply AddMonoidHom.ext
  intro a
  obtain ⟨z, rfl⟩ := map_surjective_of_localHom (residue R) residue_surjective n a
  rw [flagClass_of_map, flagClass_of_map, ← sub_eq_zero, ← QuotientAddGroup.mk_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨flagPair f z, residues_flagPair f g ht hs z⟩

theorem flagClass_eq_of_t_eq (ht : f.t = g.t) (n : ℕ) :
    flagClass f n = flagClass g n := by
  cases f
  cases g
  dsimp only at ht
  subst_vars
  rfl

end AlgebraicGeometry.RingMilnor.Surface.Gersten
