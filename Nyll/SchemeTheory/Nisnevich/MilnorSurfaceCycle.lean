/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceResidue
public import StacksFrontier.AlgebraicGeometry.Chow.KeyLemma.TameSymbolReciprocityNormal

/-! # The Gersten differential from prime divisors to the closed point

On a two-dimensional normal Noetherian local domain the sum of the
orders of all Milnor residues vanishes by the local reciprocity law.
The order on a singular divisor uses lengths in its own local ring.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (hdim : ringKrullDim R = 2)

/-- Order of vanishing on the local curve defined by a height-one prime. -/
def branchOrder (p : HeightOnePrime R) : Additive (Kappa p)ˣ →+ ℤ where
  toFun z := heightOneOrd hdim p z.toMul
  map_zero' := heightOneOrd_one hdim p
  map_add' x y := heightOneOrd_mul hdim p x.toMul y.toMul

open scoped Classical in
/-- The second differential, with all orders taken at the closed point. -/
def cycle : Residues R →+ ℤ := DFinsupp.sumAddHom (branchOrder hdim)

@[simp]
theorem cycle_single (p : HeightOnePrime R) (z : Additive (Kappa p)ˣ) :
    cycle hdim (single p z) = branchOrder hdim p z := by
  classical
  exact DFinsupp.sumAddHom_single (branchOrder hdim) p z

theorem cycle_eq_finsum (x : Residues R) :
    cycle hdim x = ∑ᶠ p : HeightOnePrime R, branchOrder hdim p (x p) := by
  classical
  rw [cycle, DFinsupp.sumAddHom_apply]
  symm
  refine finsum_eq_sum_of_support_subset _ (s := x.support) ?_
  intro p hp
  apply DFinsupp.mem_support_iff.mpr
  intro h
  exact hp (by simp only [h, map_zero])

variable [IsDomain R] [IsIntegrallyClosed R]

theorem branchOrder_residueAt_symbol (p : HeightOnePrime R) (a : Fin 2 → (FractionRing R)ˣ) :
    branchOrder hdim p (residueAt p (symbol a)) =
      fracTameSymbolOrderAt hdim p (normalHeightOneSymbol p) (a 1) (a 0) := by
  let : IsDiscreteValuationRing (At p) := dvr p
  let : Ring.KrullDimLE 1 (At p) :=
    krullDimLE_localization_of_height_eq_one p.val.asIdeal p.property
  rw [residueAt, ← tamePair_eq_residue (FractionRing R) (normalHeightOneSymbol p),
    tamePair_symbol]
  rfl

variable [IsLocalRing R]

/-- Reciprocity for the entire degree-two Milnor group. -/
theorem cycle_comp_residues : (cycle hdim).comp (residues R) = 0 := by
  apply hom_ext
  intro a
  rw [AddMonoidHom.comp_apply, cycle_eq_finsum]
  simp only [residues_apply, branchOrder_residueAt_symbol]
  exact fracTameSymbolOrderAt_finsum_eq_zero_of_isIntegrallyClosed hdim _ _

@[simp]
theorem cycle_residues (x : K (FractionRing R) 2) : cycle hdim (residues R x) = 0 :=
  DFunLike.congr_fun (cycle_comp_residues hdim) x

theorem residues_range_le_cycle_ker : (residues R).range ≤ (cycle hdim).ker := by
  rintro _ ⟨x, rfl⟩
  exact cycle_residues hdim x

end AlgebraicGeometry.RingMilnor.Surface
