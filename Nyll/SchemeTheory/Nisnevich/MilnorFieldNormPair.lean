/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormProjection
public import Nyll.SchemeTheory.Nisnevich.MilnorFiniteField

/-!
# Surface reciprocity for an arbitrary pair multiplied by integral classes

No restriction is imposed on the poles and zeros of the two entries.
In addition, for finite residue fields the higher target groups vanish.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

open Stacks.Chow IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hdim : ringKrullDim R = 2) {n : ℕ}

theorem boundary_residues_finite [IsDomain R] [IsIntegrallyClosed R] [Finite (ResidueField R)]
    (x : K (FractionRing R) (n + 2 + 2)) :
    boundary hdim (n + 2) (residues R (n + 2) x) = 0 :=
  eq_zero_of_finite _

variable [IsDomain R] [IsIntegrallyClosed R] [IsNagataRing R]

local notation "F" => FractionRing R
local notation "U" => DVR.unitInField R F

omit [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R] [IsNagataRing R] in
private theorem pair_prepend (a b c : Fˣ) (z : K F n) :
    prepend a (prepend b (prepend c z)) = prepend c (prepend a (prepend b z)) := by
  rw [prepend_anti b c, map_neg, prepend_anti a c, neg_neg]

theorem boundary_residues_pair_symbol (a b : Fˣ) (x : Fin n → Rˣ) :
    boundary hdim n (residues R n (prepend a (prepend b (symbol (U ∘ x))))) = 0 := by
  induction n with
  | zero => exact boundary_residues_zero hdim _
  | succ n ih =>
    rw [← Fin.cons_self_tail x, Fin.comp_cons, ← prepend_symbol, pair_prepend,
      boundary_residues_prepend_unit, ih, map_zero]

theorem boundary_residues_pair_map (a b : Fˣ) (x : K R n) :
    boundary hdim n (residues R n (prepend a (prepend b (map (algebraMap R F) n x)))) = 0 := by
  have h : (boundary hdim n).comp ((residues R n).comp ((prepend a).comp
      ((prepend b).comp (map (algebraMap R F) n)))) = 0 := by
    apply hom_ext
    intro y
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, map_symbol]
    exact boundary_residues_pair_symbol hdim a b y
  exact DFunLike.congr_fun h x

end AlgebraicGeometry.RingMilnor.Surface.Gersten
